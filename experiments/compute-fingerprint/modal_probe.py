"""Stream pinned H200 recordings into a local archive of compressed measurements."""

import json
from pathlib import Path

import modal


app = modal.App("compute-fingerprint-meter")
image = (
    modal.Image.debian_slim(python_version="3.12")
    .uv_pip_install("numpy==2.2.6", "huggingface_hub==1.3.4")
    .env({"HF_HUB_DISABLE_XET": "1", "HF_HUB_DOWNLOAD_TIMEOUT": "40"})
    .add_local_python_source("probe")
)


@app.function(image=image, cpu=(1, 2), memory=1536, max_containers=16,
              scaledown_window=5, timeout=240, retries=0)
def extract(paths):
    import hashlib
    import tempfile

    import numpy as np
    from huggingface_hub import hf_hub_download

    from probe import REPO, REVISION, compress

    completed = []
    failed = []
    for path in paths:
        try:
            with tempfile.TemporaryDirectory() as directory:
                filename = hf_hub_download(
                    REPO, path, repo_type="dataset", revision=REVISION,
                    local_dir=directory, token=False,
                )
                with open(filename, "rb") as stream:
                    digest = hashlib.file_digest(stream, "sha256").hexdigest()
                values = compress(np.load(filename, allow_pickle=False))
                completed.append((path, digest, values.tobytes()))
        except Exception as error:
            failed.append((path, type(error).__name__, str(error)[:100]))
    return completed, failed


def recordings():
    files = json.loads(Path("runs/h200/files.json").read_text())["siblings"]
    paths = sorted(row["rfilename"] for row in files if "/channels/power/" in row["rfilename"]
                   and row["rfilename"].endswith(".npy"))
    if len(paths) != 1610 or len(set(paths)) != len(paths):
        raise ValueError("Unexpected dataset inventory")
    return paths


@app.local_entrypoint()
def main(smoke: bool = False):
    # Cache completed outputs across interrupted runs without ever retaining raw traces.
    paths = recordings()
    cache = Path("runs/packets")
    cache.mkdir(exist_ok=True, parents=True)
    index = {path: cache / f"{i:04d}.bin" for i, path in enumerate(paths)}
    pending = [path for path in paths if not index[path].exists()]
    if smoke:
        pending = pending[:2]
    batches = [pending[i:i + 10] for i in range(0, len(pending), 10)]
    errors = []
    count = 0
    for result in extract.map(batches, order_outputs=False, return_exceptions=True):
        if isinstance(result, Exception):
            print(type(result).__name__, str(result)[:120])
            continue
        completed, failed = result
        for path, digest, values in completed:
            if len(values) != 125 * 9 * 4:
                raise ValueError(path)
            index[path].write_bytes(bytes.fromhex(digest) + values)
        errors.extend(failed)
        count += len(completed)
        if count % 100 == 0 or count + len(errors) == len(pending):
            print(f"{count} completed, {len(errors)} failures", flush=True)
    if errors:
        print(errors[:2])
    if count != len(pending):
        raise RuntimeError("Incomplete: cached successful traces; check failures before resuming.")
