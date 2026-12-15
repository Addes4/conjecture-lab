"""Fetch the HumanPilot public Visium inputs to a separate scratch directory."""

import argparse
import csv
import hashlib
import json
import math
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import quote

import h5py
import numpy as np


COMMIT = "044446d6bd8fc154aa74f7be62ec67effb1ec376"
GITHUB = f"https://raw.githubusercontent.com/LieberInstitute/HumanPilot/{COMMIT}"
BUCKET = "https://spatial-dlpfc.s3.us-east-2.amazonaws.com/h5"
FIRST = {
    151507: "15_55_14", 151508: "18_18_25", 151669: "16_10_07",
    151670: "19_09_31", 151673: "17_14_24", 151674: "19_42_45",
}
SECOND = {
    151509: "14_51_11", 151510: "15_12_27", 151671: "15_29_00",
    151672: "16_10_00", 151675: "16_59_28", 151676: "17_25_53",
}
MATCH = """
SLC17A7 GAD1 AQP4 MBP PLP1 GFAP SLC1A2 CAMK2A NRN1 RORB RELN SATB2 CUX2
PVALB NRGN SYT1 TBR1 BCL11B SST PTPRZ1 NEFL CNP CLDN11 SLC1A3 LAMP5
FABP7 VIM SYT2 TUBB3 MAP2 CLDN5 AIF1
""".split()
TARGETS = "SNAP25 MOBP PCP4 CUX1 GAD2 SYP CALB1 CALB2 MAG ALDOC NEFM SLC6A1".split()


def sources(sample):
    if sample in FIRST:
        folder = "First_Round"
        stamp = "2019-12-19 " + FIRST[sample]
    else:
        folder = "Second_Round"
        stamp = "2019-12-30 " + SECOND[sample]
    annotation = f"spatialLIBD_layerGuesses_{quote(stamp)}_{sample}.csv"
    return {
        f"{sample}.h5": f"{BUCKET}/{sample}_filtered_feature_bc_matrix.h5",
        f"{sample}.txt": f"{GITHUB}/10X/{sample}/tissue_positions_list.txt",
        f"{sample}.csv": f"{GITHUB}/Analysis/Layer_Guesses/{folder}/{annotation}",
    }


def download(item):
    path, url = item
    if not path.exists():
        temporary = path.with_name(path.name + ".partial")
        subprocess.run(["curl", "-fsSL", "--retry", "9", "--retry-max-time", "600",
                        "--connect-timeout", "25", "-o", temporary, url], check=True)
        temporary.rename(path)
    with path.open("rb") as handle:
        digest = hashlib.file_digest(handle, "sha256").hexdigest()
    return [path.name, digest, url]


def matrix(path, redact):
    with h5py.File(path) as handle:
        group = handle["matrix"]
        features = list(group["features/name"].asstr()[:])
        names = MATCH + TARGETS
        if any(features.count(gene) != 1 for gene in names):
            raise ValueError(f"Missing or duplicate panel genes in {path}")
        lookup = np.full(len(features), -1, dtype=int)
        for i, gene in enumerate(names):
            lookup[features.index(gene)] = i
        barcodes = group["barcodes"].asstr()[:]
        columns = group["indptr"][:]
        values = group["data"][:]
        rows = lookup[group["indices"][:]]
    panel = np.zeros((len(barcodes), len(names)), dtype=int)
    depth = np.zeros(len(barcodes), dtype=int)
    for i in range(len(barcodes)):
        section = slice(columns[i], columns[i + 1])
        indices = rows[section]
        keep = indices >= 0
        panel[i, indices[keep]] = values[section][keep]
        depth[i] = int(values[section].sum()) - int(panel[i, len(MATCH):].sum())
    if depth.min() <= 0:
        raise ValueError("Zero non-target depth")
    if redact:
        # MBP and PCP4 helped the annotator. Exclude both from the entire
        # analysis, including depth. PCP4 is already outside the denominator.
        depth -= panel[:, MATCH.index("MBP")]
        panel = panel[:, [gene not in ("MBP", "PCP4") for gene in names]]
    return barcodes, np.log1p(panel * 10000 / depth[:, None]).round(5)


def convert(root, sample, redact):
    with (root / f"{sample}.txt").open() as handle:
        positions = {row[0]: (int(row[2]), int(row[3])) for row in csv.reader(handle) if row[1] == "1"}
    with (root / f"{sample}.csv").open() as handle:
        # Some annotation exports also contain spots from earlier sessions.
        # Slide barcodes are reused, so barcode alone is not a unique key.
        records = [row for row in csv.DictReader(handle) if row["sample_name"] == str(sample)]
        layers = {row["spot_name"]: row["layer"] for row in records}
        if len(layers) != len(records):
            raise ValueError(f"Repeated annotation in {sample}")
    barcodes, profiles = matrix(root / f"{sample}.h5", redact)
    cells = []
    for barcode, values in zip(barcodes, profiles):
        row, col = positions[barcode]
        label = layers.get(barcode)
        if label in ("", "NA"):
            label = None
        cells.append({
            "x": col * 50, "y": round(row * 50 * math.sqrt(3), 4), "layer": label,
            "type": "Unannotated", "expression": values.tolist(), "weight": 1,
        })
    labelled = sum(bool(cell["layer"]) for cell in cells)
    if not labelled or labelled != len(records):
        raise ValueError(f"Barcode join failed for {sample}")
    excluded = {"MBP", "PCP4"} if redact else set()
    item = {"id": str(sample), "landmarks": [], "cells": cells,
            "genes": [g for g in MATCH + TARGETS if g not in excluded],
            "heldOut": [g for g in TARGETS if g not in excluded]}
    suffix = "-redacted" if redact else ""
    (root / f"{sample}{suffix}.json").write_text(json.dumps(item, separators=(",", ":")))
    return len(cells), labelled


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scratch", type=Path)
    root = parser.parse_args().scratch
    root.mkdir(exist_ok=True, parents=True)
    ids = sorted([*FIRST, *SECOND])
    items = [(root / name, url) for sample in ids for name, url in sources(sample).items()]
    with ThreadPoolExecutor(max_workers=3) as pool:
        provenance = list(pool.map(download, items))
    with (root / "cortex-inputs.csv").open("w") as handle:
        writer = csv.writer(handle, lineterminator="\n")
        writer.writerow(["file", "sha256", "source"])
        writer.writerows(provenance)
    for redact in (False, True):
        totals = [convert(root, sample, redact) for sample in ids]
        count = sum(row[0] for row in totals)
        labelled = sum(row[1] for row in totals)
        if count != 47681 or count - labelled != 352:
            raise ValueError(f"Published totals not recovered: {count} spots, {labelled} labelled")
        print("Redacted:", redact, count, "spots,", labelled, "labelled")


if __name__ == "__main__":
    main()
