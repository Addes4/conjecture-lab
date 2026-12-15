"""Nine bounded, ephemeral sessions: three device types × three seeds."""

import gzip
import json
from pathlib import Path

import modal


app = modal.App("compute-fingerprint-validation")
image = (
    modal.Image.debian_slim(python_version="3.12")
    .uv_pip_install("torch==2.8.0", "numpy==2.2.6", "psutil==7.0.0", "nvidia-ml-py==12.575.51")
    .add_local_python_source("capture", "workloads", "validation")
)


@app.function(image=image, gpu="L4", retries=0, timeout=600, scaledown_window=5, max_containers=3)
def record(sku, seed):
    from validation import session

    runs = session(sku, seed)
    return gzip.compress(json.dumps(runs, allow_nan=False, separators=(",", ":")).encode(), mtime=0)


@app.local_entrypoint()
def main():
    output = Path("research/validation")
    output.mkdir(parents=True, exist_ok=True)
    calls = {}
    for sku in ("L4", "A100-40GB", "H100"):
        worker = record.with_options(gpu="H100!" if sku == "H100" else sku)
        for seed in (101, 102, 103):
            path = output / f"{sku}-{seed}.json.gz"
            if not path.exists():
                calls[path] = worker.spawn(sku, seed)
    failed = []
    for path, call in calls.items():
        try:
            archive = call.get()
            if len(json.loads(gzip.decompress(archive))) != 42:
                raise ValueError("Incomplete block")
            with path.open("xb") as destination:
                destination.write(archive)
            print(path, flush=True)
        except Exception as error:
            print(path, error)
            failed.append(path)
    if failed:
        raise RuntimeError(f"Failed sessions: {failed}")
