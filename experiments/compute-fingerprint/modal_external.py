"""Optional CPU-only build of the secondary open-data feature archive."""

from pathlib import Path
from tempfile import TemporaryDirectory

import modal


app = modal.App("compute-fingerprint-external")
image = (
    modal.Image.debian_slim(python_version="3.12")
    .uv_pip_install("numpy==2.2.6", "scipy==1.15.3")
    .add_local_python_source("external_data")
)


@app.function(image=image, cpu=(1, 2), memory=4096, timeout=1200,
              max_containers=1, retries=0, scaledown_window=5)
def process():
    from shutil import copyfileobj
    from urllib.request import urlopen

    from external_data import CHECKSUMS, build

    with TemporaryDirectory() as directory:
        root = Path(directory)
        for filename in CHECKSUMS:
            url = f"https://zenodo.org/records/23521636/files/{filename}?download=1"
            with urlopen(url, timeout=120) as response, (root / filename).open("wb") as out:
                copyfileobj(response, out)
        return build(root)


@app.local_entrypoint()
def main():
    path = Path("research/replication.npz")
    if path.exists():
        raise FileExistsError(path)
    path.write_bytes(process.remote())
