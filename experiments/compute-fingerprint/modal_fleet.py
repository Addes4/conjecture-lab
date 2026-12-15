"""Two simultaneous four-card sessions, one per requested allocation."""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import modal


app = modal.App("compute-fingerprint-fleet")
image = (
    modal.Image.debian_slim(python_version="3.12")
    .uv_pip_install("torch==2.8.0", "numpy==2.2.6", "psutil==7.0.0", "nvidia-ml-py==12.575.51")
    .add_local_python_source("capture", "workloads", "validation", "fleet")
)


@app.function(image=image, gpu="L4:4", cpu=5, memory=12288, timeout=820,
              max_containers=1, retries=0, scaledown_window=5)
def record(sku):
    with TemporaryDirectory() as directory:
        path = Path(directory) / "recordings.json.gz"
        subprocess.run([sys.executable, "-m", "fleet", sku, str(path)], check=True, timeout=800)
        return path.read_bytes()


@app.local_entrypoint()
def main():
    pending = {}
    for sku in ("L4", "H100"):
        path = Path("research") / f"fleet-{sku}.json.gz"
        if not path.exists():
            pending[path] = record.with_options(gpu=sku + ":4").spawn(sku)
    failed = []
    for path, call in pending.items():
        try:
            data = call.get()
            with path.open("xb") as stream:
                stream.write(data)
            print(path)
        except Exception as error:
            print(error)
            failed.append(path)
    if failed:
        raise RuntimeError(f"Missing fleet files: {failed}")
