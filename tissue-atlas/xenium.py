"""Convert selected Xenium cell-feature matrix columns to a local atlas file."""

import argparse
import base64
import csv
import gzip
import json
from pathlib import Path


def open_text(path):
    if path.suffix == ".gz":
        return gzip.open(path, "rt", encoding="utf-8-sig", newline="")
    return path.open(encoding="utf-8-sig", newline="")


def locate(folder, name):
    compressed = folder / (name + ".gz")
    if compressed.exists():
        return compressed
    return folder / name


def read_types(path):
    labels = {}
    with open_text(path) as handle:
        for row in csv.DictReader(handle):
            if row["cell_id"] in labels:
                raise ValueError(f"Duplicate annotation for {row['cell_id']}")
            labels[row["cell_id"]] = row["type"]
    return labels


def read_cells(folder, bounds, labels, genes, limit):
    cells = {}
    with open_text(locate(folder, "cells.csv")) as handle:
        for row in csv.DictReader(handle):
            cell_id = row["cell_id"]
            x = float(row["x_centroid"])
            y = float(row["y_centroid"])
            if bounds:
                left, top, right, bottom = bounds
                if not (left <= x <= right and top <= y <= bottom):
                    continue
            if cell_id in cells:
                raise ValueError(f"Duplicate cell ID {cell_id}")
            if len(cells) >= limit:
                raise ValueError("Over 150,000 cells. Select smaller section bounds.")
            cells[cell_id] = {
                "id": cell_id,
                "x": x,
                "y": y,
                "type": labels.get(cell_id) or "Unannotated",
                "expression": [0] * len(genes),
            }
    if len(cells) < 8:
        raise ValueError(f"Too few cells selected from {folder}")
    return cells


def read_matrix(folder, cells, genes):
    with open_text(locate(folder, "barcodes.tsv")) as handle:
        barcodes = [line.strip() for line in handle]
    if len(set(barcodes)) != len(barcodes) or not cells.keys() <= set(barcodes):
        raise ValueError("Matrix barcodes must uniquely cover all selected cell IDs.")

    with open_text(locate(folder, "features.tsv")) as handle:
        names = [row[1] for row in csv.reader(handle, delimiter="\t")]
    selected = {}
    for index, gene in enumerate(genes):
        if names.count(gene) != 1:
            raise ValueError(f"Expected one feature named {gene!r} in {folder}")
        selected[names.index(gene) + 1] = index

    # Matrix Market uses one-based feature rows and cell columns. Stream
    # the triplets so that the full sparse matrix never needs to be loaded.
    with open_text(locate(folder, "matrix.mtx")) as handle:
        rows = (line for line in handle if line.strip() and not line.startswith("%"))
        dimensions = next(rows, "")
        features, columns, expected = map(int, dimensions.split())
        if features != len(names) or columns != len(barcodes):
            raise ValueError(f"Inconsistent matrix dimensions in {folder}")
        count = 0
        for line in rows:
            feature, column, value = map(int, line.split())
            count += 1
            if not (1 <= feature <= features and 1 <= column <= columns and value >= 0):
                raise ValueError(f"Invalid matrix entry in {folder}: {line}")
            if feature not in selected:
                continue
            cell = cells.get(barcodes[column - 1])
            if cell is not None:
                cell["expression"][selected[feature]] += value
        if count != expected:
            raise ValueError(f"Expected {expected} entries in {folder}, found {count}")


def convert(manifest_path):
    root = manifest_path.parent
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    genes = manifest["genes"]
    if not 1 <= len(genes) <= 128 or len(genes) != len(set(genes)):
        raise ValueError("Specify 1–128 distinct gene names.")
    held_out = manifest.get("heldOut", [])
    if not set(held_out) <= set(genes):
        raise ValueError("Every held-out gene must be included in genes.")
    if not 2 <= len(manifest["sections"]) <= 32:
        raise ValueError("Specify 2–32 consecutive sections.")
    sections = []
    remaining = 150000
    for item in manifest["sections"]:
        if sections and item["z"] <= sections[-1]["z"]:
            raise ValueError("Sections must be in increasing z order.")
        folder = root / item["folder"]
        labels = {}
        if item.get("annotations"):
            labels = read_types(root / item["annotations"])
        cells = read_cells(folder, item.get("bounds"), labels, genes, remaining)
        read_matrix(folder / "cell_feature_matrix", cells, genes)
        remaining -= len(cells)
        section = {
            "id": item["id"],
            "z": item["z"],
            "landmarks": item.get("landmarks", []),
            "cells": list(cells.values()),
        }
        if "image" in item:
            image = item["image"].copy()
            path = root / image.pop("path")
            kind = {".jpg": "jpeg", ".jpeg": "jpeg", ".png": "png"}[path.suffix.lower()]
            encoded = base64.b64encode(path.read_bytes()).decode("ascii")
            image["src"] = f"data:image/{kind};base64,{encoded}"
            section["image"] = image
        sections.append(section)
    return {"name": manifest["name"], "genes": genes, "heldOut": held_out, "sections": sections}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    try:
        data = convert(args.manifest)
        output = json.dumps(data, separators=(",", ":"), allow_nan=False).encode()
        if len(output) > 64 * 1024 * 1024:
            raise ValueError("Over 64 MiB. Select fewer genes, smaller bounds or smaller images.")
        with args.output.open("xb") as handle:
            handle.write(output)
    except (OSError, KeyError, TypeError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
