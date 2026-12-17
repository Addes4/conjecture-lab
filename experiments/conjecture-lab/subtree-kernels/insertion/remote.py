"""Run the sign certificate and the edge-subset cross-check on Modal CPUs."""

from pathlib import Path

import modal


app = modal.App("distance-two-insertions")
root = Path(__file__).resolve().parents[1]
image = modal.Image.debian_slim(python_version="3.12")
for name in ("kernel", "signs", "insertion/longest", "insertion/addition",
             "insertion/audit", "insertion/transition"):
    image = image.add_local_file(root / f"{name}.py", f"/root/subtree-kernels/{name}.py")
reference = root.parent / "subtree-deletion" / "verify.py"
image = image.add_local_file(reference, "/root/subtree-deletion/verify.py")


@app.function(image=image, cpu=1, memory=1024, max_containers=2, timeout=180, retries=0)
def verify(module):
    import subprocess
    import time

    start = time.monotonic()
    subprocess.run(["python3", "-B", "-m", module], cwd="/root/subtree-kernels", check=True)
    return module, time.monotonic() - start


@app.local_entrypoint()
def main(transition_only: bool = False):
    modules = ["insertion.transition"]
    if not transition_only:
        modules.extend(["insertion.addition", "insertion.audit"])
    for module, seconds in verify.map(modules):
        print(f"{module} passed in {seconds:.2f} seconds.")
