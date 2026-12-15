"""Recount the matched GPU comparison from the saved telemetry, using Python 3."""

import gzip
import json
from collections import defaultdict
from pathlib import Path
from statistics import median

DATA = Path(__file__).resolve().parent / "research"
MODES = {"one", "inference", "different_batch", "all"}


def read_blocks():
    blocks = defaultdict(dict)
    for device in ("L4", "H100"):
        with gzip.open(DATA / f"fleet-{device}.json.gz") as stream:
            runs = json.load(stream)
        for run in runs:
            key = (device, run["family"], run["seed"], run["batch"])
            mode = run["mode"]
            if mode in blocks[key] or len(run["samples"]) != 50 or run["sku"] != device:
                raise ValueError(f"Unexpected run for {key} {mode}")
            blocks[key][mode] = median(sample["spread"] for sample in run["samples"])
        if len(runs) != 96:
            raise ValueError(f"Expected 96 runs for {device}")
    if any(set(group) != MODES for group in blocks.values()):
        raise ValueError("Incomplete matched set")
    return list(blocks.values())


def main():
    blocks = read_blocks()
    larger = sum(b["different_batch"] > b["one"] for b in blocks)
    changes = [median(b[m] - b["inference"] for b in blocks)
               for m in ("different_batch", "one")]
    print(f"Changing the inference batch produced more spread in {larger}/{len(blocks)} blocks.")
    print(f"Median increases in percentage points: batch {changes[0]:.2f}, training {changes[1]:.2f}")
    if larger != 48 or [round(x, 2) for x in changes] != [14.03, 0.73]:
        raise ValueError("Measurements disagree with the published comparison")


if __name__ == "__main__":
    main()
