"""One bounded CPU job per model, returning only 5 Hz meter outputs."""

import hashlib
import io
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import modal


app = modal.App("compute-fingerprint-superposition")
image = (
    modal.Image.debian_slim(python_version="3.12")
    .uv_pip_install("numpy==2.2.6", "huggingface_hub==1.3.4")
    .env({"HF_HUB_DISABLE_XET": "1", "HF_HUB_DOWNLOAD_TIMEOUT": "40"})
    .add_local_python_source("probe", "aggregate")
)


@app.function(image=image, cpu=(1, 2), memory=6144, max_containers=10,
              scaledown_window=5, timeout=540, retries=0)
def panel(job):
    import numpy as np
    from huggingface_hub import hf_hub_download

    from aggregate import CONDITIONS, mix
    from probe import REPO, REVISION

    name, seed, sources = job
    with TemporaryDirectory() as directory:
        raw, frames = [], []
        for condition in CONDITIONS:
            signals, summaries = [], []
            for path, packet in sources[condition]:
                filename = hf_hub_download(
                    REPO, path, repo_type="dataset", revision=REVISION, local_dir=directory, token=False,
                )
                with open(filename, "rb") as stream:
                    if hashlib.file_digest(stream, "sha256").digest() != packet[:32]:
                        raise ValueError(f"Mismatched source: {path}")
                signals.append(np.load(filename, allow_pickle=False, mmap_mode="r"))
                summaries.append(np.frombuffer(packet[32:], dtype="<f4").reshape(125, 9))
            raw.append(signals)
            frames.append(summaries)
        direct, shortcut = mix(raw, frames, seed)
    buffer = io.BytesIO()
    np.savez_compressed(buffer, model=name, seed=seed, direct=direct, shortcut=shortcut)
    return name, buffer.getvalue()


def jobs():
    files = json.loads(Path("runs/h200/files.json").read_text())["siblings"]
    paths = sorted(item["rfilename"] for item in files if "/channels/power/" in item["rfilename"]
                   and item["rfilename"].endswith(".npy"))
    grouped = {}
    for index, path in enumerate(paths):
        label = path.split("/")[2]
        for condition in ("inference", "training_full", "training_lora"):
            if f"_{condition}_bs" in label:
                name = label.split("_")[0]
                packet = Path(f"runs/packets/{index:04d}.bin").read_bytes()
                grouped.setdefault(name, {}).setdefault(condition, []).append((path, packet))
    if len(grouped) != 17:
        raise ValueError("Unexpected model inventory")
    for index, (name, sources) in enumerate(sorted(grouped.items())):
        if len(sources) != 3 or any(len(items) != 10 for items in sources.values()):
            raise ValueError(name)
        yield name, 731 + index, sources


@app.local_entrypoint()
def main():
    output = Path("research/mixtures")
    output.mkdir(exist_ok=True, parents=True)
    plan = [job for job in jobs() if not (output / f"{job[0]}.npz").exists()]
    failures = 0
    for result in panel.map(plan, order_outputs=False, return_exceptions=True):
        if isinstance(result, Exception):
            print(type(result).__name__, str(result)[:200])
            failures += 1
            continue
        name, archive = result
        (output / f"{name}.npz").write_bytes(archive)
        print(name, flush=True)
    if failures:
        raise RuntimeError(f"{failures} failed panels")
