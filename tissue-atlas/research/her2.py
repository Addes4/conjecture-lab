"""Build a compact CC BY 4.0 derivative of Zenodo 4751624 on macOS."""

import argparse
import base64
import csv
import gzip
import hashlib
import json
import math
import statistics
import subprocess
from pathlib import Path


HERE = Path(__file__).resolve().parent
CHECKSUMS = {
    "count-matrices": "d0dd522b61892435d21ac437af289ae5",
    "spot-selections": "edd47d57c97d9563ca9f3ccc70767c7b",
    "images": "383e23ac398790dbdb408ec7b8b5d3b2",
    "meta": "57d358398d7f8cc1410398aa032ff029",
}
# Keep targets out of both the registration panel and library size denominator.
MATCH = """
EPCAM KRT8 KRT18 CDH1 MUC1 GATA3 COL3A1 COL1A2 LUM VIM SPARC FN1
C1QA LYZ HLA-DRA CD79A JCHAIN CD3D PTPRC CXCL13 CD8A CD4 NKG7
PECAM1 MGP B2M LGALS3 APOE S100A8 S100A9 CXCL12 CCL5
""".split()
TARGETS = "ERBB2 KRT19 COL1A1 DCN CD74 IGKC TRBC1 CD68 VWF ACTA2 SPP1 FASN".split()
GENES = MATCH + TARGETS


def unpack(root):
    # Passwords published by the authors in the HER2ST repository README.
    for name, expected in CHECKSUMS.items():
        archive = root / f"{name}.zip"
        with archive.open("rb") as handle:
            digest = hashlib.file_digest(handle, "md5").hexdigest()
        if digest != expected:
            raise ValueError(f"Zenodo checksum mismatch: {archive}")
        password = "zNLXkYk3Q9znUseS" if name in ("images", "count-matrices") else "yUx44SzG6NdB32gY"
        cmd = ["bsdtar", "--passphrase", password, "-xf", str(archive), "-C", str(root)]
        if name == "images":
            cmd.append("images/HE/*")
        subprocess.run(cmd, check=True)


def read_marks():
    marks = {}
    with (HERE / "fiducials.csv").open() as handle:
        for row in csv.DictReader(handle):
            marks[row["section"]] = [
                (row[f"feature{i}"], float(row[f"x{i}"]), float(row[f"y{i}"])) for i in range(1, 5)
            ]
    return marks


def read_labels(root, section):
    path = root / f"{section}_labeled_coordinates.tsv"
    if not path.exists():
        return {}
    labels = {}
    with path.open() as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            if "NA" in (row["x"], row["y"]):
                continue
            key = f"{round(float(row['x']))}x{round(float(row['y']))}"
            labels[key] = row["label"]
    return labels


def calibrate(rows, axis, pixels):
    # The selection table maps corrected array coordinates to original pixels.
    # Estimate each image's offset as well as scale (A6 has different offsets).
    array = [float(r[f"new_{axis}"]) for r in rows]
    image = [float(r[f"pixel_{axis}"]) for r in rows]
    slope, offset = statistics.linear_regression(array, image)
    if slope <= 0 or statistics.correlation(array, image) < 0.999:
        raise ValueError("Expected an axis-aligned spot/image calibration.")
    return -200 * offset / slope, 200 * pixels / slope


def histology(root, section, rows):
    path = root / "images" / "HE" / f"{section}.jpg"
    output = root / f"preview-{section}.jpg"
    meta = subprocess.check_output(["sips", "-g", "pixelWidth", "-g", "pixelHeight", path], text=True)
    dimensions = {line.split(":")[0].strip(): int(line.split(":")[1]) for line in meta.splitlines() if "pixel" in line}
    x, width = calibrate(rows, "x", dimensions["pixelWidth"])
    y, height = calibrate(rows, "y", dimensions["pixelHeight"])
    subprocess.run(["sips", "-z", "720", "672", "-s", "format", "jpeg", "-s", "formatOptions",
                    "78", path, "--out", output], check=True, stdout=subprocess.DEVNULL)
    encoded = base64.b64encode(output.read_bytes()).decode("ascii")
    return {"x": x, "y": y, "width": width, "height": height, "src": f"data:image/jpeg;base64,{encoded}"}


def read_counts(root, section, positions):
    labels = read_labels(root, section)
    spots = []
    with gzip.open(root / "count-matrices" / f"{section}.tsv.gz", "rt") as handle:
        names = handle.readline().rstrip().split("\t")[1:]
        if any(names.count(gene) != 1 for gene in GENES):
            raise ValueError(f"Missing or non-unique panel member in {section}: "
                             f"{[g for g in GENES if names.count(g) != 1]}")
        indices = [names.index(gene) for gene in GENES]
        for line in handle:
            key, values = line.rstrip().split("\t", 1)
            if key not in positions:
                continue
            counts = list(map(int, values.split("\t")))
            if len(counts) != len(names):
                raise ValueError(f"Bad matrix row in {section} at {key}")
            panel = [counts[i] for i in indices]
            depth = sum(counts) - sum(panel[len(MATCH):])
            if depth <= 0:
                continue
            x, y = positions[key]
            spot = {"id": key, "x": x, "y": y, "depth": depth, "counts": panel,
                    "expression": [round(math.log1p(10000 * value / depth), 5) for value in panel]}
            if key in labels:
                spot["pathology"] = labels[key]
            spots.append(spot)
    return spots


def make_section(root, section, z, marks):
    with gzip.open(root / f"{section}_selection.tsv.gz", "rt") as handle:
        rows = [row for row in csv.DictReader(handle, delimiter="\t") if row["selected"] == "1"]
    positions = {row["x"] + "x" + row["y"]: [round(float(row[f"new_{axis}"]) * 200, 2)
                                            for axis in "xy"] for row in rows}
    image = histology(root, section, rows)
    landmarks = []
    for name, x, y in marks[section]:
        landmarks.append({"id": name, "x": round(image["x"] + image["width"] * x / 420, 2),
                          "y": round(image["y"] + image["height"] * y / 450, 2)})
    spots = read_counts(root, section, positions)
    return {"id": section, "z": z, "image": image, "landmarks": landmarks, "cells": spots}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path)
    args = parser.parse_args()
    root = args.archives.resolve()
    unpack(root)
    marks = read_marks()
    folder = HERE / "series"
    folder.mkdir(exist_ok=True)
    for case in "ABCDEFGH":
        count, spacing = (6, 32) if case <= "D" else (3, 16)
        sections = [make_section(root, f"{case}{i + 1}", i * spacing, marks) for i in range(count)]
        dataset = {
            "name": f"HER2+ breast tumor {case}", "unit": "spot", "case": case,
            "source": "Alma Andersson, Zenodo 4751624 (CC BY 4.0), https://doi.org/10.5281/zenodo.4751624",
            "changes": "Panel subset, log1p per 10k non-target counts, rescaled H&E, visual H&E fiducials by Tissue Atlas.",
            "genes": GENES, "heldOut": TARGETS, "sections": sections,
        }
        (folder / f"{case}.json").write_text(json.dumps(dataset, separators=(",", ":")) + "\n")
        print(case, [len(s["cells"]) for s in sections], flush=True)


if __name__ == "__main__":
    main()
