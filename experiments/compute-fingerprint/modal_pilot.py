"""Optional short L4 study. Run with `modal run modal_pilot.py` from here."""

from pathlib import Path

import modal


app = modal.App("compute-fingerprint-pilot")
image = (
    modal.Image.debian_slim(python_version="3.12")
    .uv_pip_install("torch==2.8.0", "numpy==2.2.6", "psutil==7.0.0", "nvidia-ml-py==12.575.51")
    .add_local_python_source("capture", "workloads")
)


@app.function(image=image, gpu="L4", timeout=420, retries=0)
def record():
    from argparse import Namespace
    from tempfile import TemporaryDirectory

    from capture import capture

    with TemporaryDirectory() as directory:
        path = Path(directory) / "study.jsonl"
        capture(Namespace(device="cuda", threads=2, repeats=2, batch=2048,
                          seed=42, interval=100, samples=112, output=path))
        return path.read_bytes()


@app.local_entrypoint()
def main(output: str = "gpu-pilot.jsonl"):
    path = Path(output)
    if path.exists():
        raise FileExistsError(path)
    data = record.remote()
    with path.open("xb") as stream:
        stream.write(data)
    print(f"Wrote {path}")
