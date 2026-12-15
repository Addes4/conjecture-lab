"""Run independent nauty geng residue classes on Modal CPUs."""

import json
import re
import subprocess
from pathlib import Path

import modal


app = modal.App("sidep-conjecture-census")
source = Path(__file__).with_name("census.cpp")
nauty = "https://pallini.di.uniroma1.it/nauty2_9_3.tar.gz"
digest = "9fc4edae04f88a0f5883985be3b39cf7f898fd6cc96e96b9ee25452743cc1b5b"
image = (
    modal.Image.debian_slim(python_version="3.12")
    .apt_install("g++", "make", "curl", "ca-certificates")
    .workdir("/opt")
    .run_commands(
        f"curl -fsSL --retry 3 -o nauty.tar.gz {nauty}",
        f"echo '{digest}  nauty.tar.gz' | sha256sum -c -",
        "tar -xzf nauty.tar.gz",
    )
    .workdir("/opt/nauty2_9_3")
    .run_commands("./configure", "make -j2 geng")
    .add_local_file(source, "/opt/census.cpp", copy=True)
    .run_commands("g++ -O3 -std=c++20 -mpopcnt /opt/census.cpp -o /opt/census")
)


@app.function(image=image, cpu=1, memory=512, max_containers=24, timeout=900)
def check_class(order: int, residue: int, classes: int):
    command = ["/opt/nauty2_9_3/geng", "-D5", str(order), f"{residue}/{classes}"]
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as generator:
        result = subprocess.run(
            ["/opt/census", str(order)], stdin=generator.stdout,
            stdout=subprocess.PIPE, text=True, check=True,
        )
        report = generator.stderr.read().decode()
        if generator.wait() != 0:
            raise RuntimeError(report)
    generated = int(re.search(r">Z (\d+) graphs generated", report)[1])
    lines = result.stdout.splitlines()
    numbers = dict(item.split("=") for item in lines[-1].split())
    if generated != int(numbers["total"]) or generated != int(numbers["screened"]):
        raise ValueError(f"Graph count mismatch in class {residue}")
    return {
        "residue": residue,
        "graphs": generated,
        "failures": int(numbers["failures"]),
        "examples": lines[:-1],
    }


@app.local_entrypoint()
def main(order: int = 12, classes: int = 192):
    if not (9 <= order <= 12 and 1 <= classes <= 1024):
        raise ValueError("Expected order 9 to 12 and 1 to 1024 classes")
    jobs = [(order, residue, classes) for residue in range(classes)]
    results = list(check_class.starmap(jobs, order_outputs=False))
    results.sort(key=lambda row: row["residue"])
    if [row["residue"] for row in results] != list(range(classes)):
        raise ValueError("Missing or duplicated residue class")
    summary = {
        "order": order,
        "generator": "nauty 2.9.3 geng -D5",
        "classes": classes,
        "graphs": sum(row["graphs"] for row in results),
        "failures": sum(row["failures"] for row in results),
    }
    print(summary)
    return json.dumps({**summary, "results": results}, indent=2) + "\n"
