"""Run the same three reproduction commands on a single Modal CPU."""

from pathlib import Path

import modal


app = modal.App("subtree-reversal-thresholds")
root = Path(__file__).resolve().parents[1]
image = modal.Image.debian_slim(python_version="3.12")
for name in ("kernel", "signs", "thresholds/boundary", "thresholds/certify",
             "thresholds/witness", "thresholds/audit"):
    image = image.add_local_file(root / f"{name}.py", f"/root/subtree-kernels/{name}.py")
reference = root.parent / "subtree-deletion" / "verify.py"
image = image.add_local_file(reference, "/root/subtree-deletion/verify.py")


@app.function(image=image, cpu=1, memory=512, timeout=120, retries=0)
def verify():
    import subprocess
    import time

    start = time.monotonic()
    for module in ("thresholds.witness", "thresholds.certify", "thresholds.audit"):
        subprocess.run(["python3", "-B", "-m", module], cwd="/root/subtree-kernels", check=True)
    return time.monotonic() - start


@app.local_entrypoint()
def main():
    print(f"Checks passed in {verify.remote():.2f} seconds.")
