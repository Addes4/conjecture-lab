"""Recompute the bundled scores in a scratch directory, without network access."""

import argparse
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
RESEARCH = ROOT / "research"
JOBS = {
    "meter_study": ["meter", "stopping", "replay"],
    "codec_study": ["codec"],
    "mixture_study": ["mixture"],
    "transport": ["transport"],
    "transfer": ["transfer"],
    "reference_study": ["reference"],
    "invariant": ["invariant"],
    "panel_audit": ["audit"],
    "machine": ["machine"],
    "sensitivity": ["sensitivity"],
    "interference": ["interference"],
    "geometry": ["geometry"],
    "sketch": ["sketch"],
    "fleet_study": ["fleet"],
}


def prepare(scratch):
    output = scratch / "research"
    output.mkdir()
    for pattern in ("*.npz", "*.json.gz", "mixtures", "validation"):
        for source in RESEARCH.glob(pattern):
            (output / source.name).symlink_to(source)
    return output


def check(name, expected, scratch, published=False):
    command = [sys.executable, str(ROOT / f"{name}.py")]
    if published:
        command.append("--published")
    subprocess.run(command, cwd=scratch, check=True, stdout=subprocess.DEVNULL)
    for stem in expected:
        filename = f"{stem}.json"
        actual = json.loads((scratch / "research" / filename).read_text())
        frozen = json.loads((RESEARCH / filename).read_text())
        if actual != frozen:
            raise ValueError(f"Results changed in {filename}; compare platform, versions and inputs.")
        print(f"Reproduced {filename}", flush=True)


def verify(names, published):
    with TemporaryDirectory() as directory:
        scratch = Path(directory)
        prepare(scratch)
        for name in names:
            check(name, JOBS[name], scratch)
        if published:
            (scratch / "runs").mkdir()
            (scratch / "runs/h200").symlink_to(ROOT / "runs/h200")
            check("meter_study", ["published"], scratch, published=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=JOBS, nargs="+", help="Check selected analyses")
    parser.add_argument("--published", action="store_true", help="Also check the optional Parquet comparison")
    args = parser.parse_args()
    verify(args.only or JOBS, args.published)
