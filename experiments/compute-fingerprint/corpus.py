"""Join the public H200 data by recording ID. Never rely on Parquet row order."""

import hashlib
import json
from pathlib import Path

import numpy as np

from experiment import OUTPUT
from probe import REVISION


SOURCE = Path("runs/h200")
HASHES = {
    "features_930.parquet": "ccdb5e92b3d8bdeb535438fe1fda9d4e8a567bf215872da32c6ae2b6f02803dc",
    "features_adv_680.parquet": "9842ed3a5eb4370dc18a01f415a5ce4ecf2164acf48e6cdc95e8a6f3c4a69e65",
}


def lineage(name):
    if name.startswith("qwen"):
        return "qwen"
    if name in ("mistral7b", "nemo12b"):
        return "mistral"
    return name


def table_data():
    import pyarrow.parquet as parquet

    records = {}
    for filename, checksum in HASHES.items():
        path = SOURCE / filename
        if hashlib.sha256(path.read_bytes()).hexdigest() != checksum:
            raise ValueError(f"Unexpected version of {filename}")
        table = parquet.read_table(path)
        features = [name for name in table.column_names
                    if name.startswith(("env_", "frac_", "band", "sp_")) and name != "band14"]
        if len(features) != 30:
            raise ValueError("Unexpected feature schema")
        for row in table.to_pylist():
            key = (row["label"], row["trace"])
            if key not in records:
                records[key] = {"model": row["model"], "task": row["activity"],
                                "variant": row["variant"], "features": {}}
            rates = records[key]["features"]
            if row["halvings"] in rates:
                raise ValueError(f"Repeated recording and rate: {key}")
            # Missing bands are above Nyquist; missing repetition means no reported peak.
            rates[row["halvings"]] = [row[name] if row[name] is not None else 0 for name in features]
    if len(records) != 1610 or any(len(item["features"]) != 9 for item in records.values()):
        raise ValueError("Expected nine versions of each capture")
    return records


def paths_by_key():
    files = json.loads((SOURCE / "files.json").read_text())["siblings"]
    paths = sorted(row["rfilename"] for row in files if "/channels/power/" in row["rfilename"]
                   and row["rfilename"].endswith(".npy"))
    keys = [(path.split("/")[2], int(Path(path).stem.split("_")[-1])) for path in paths]
    if len(keys) != 1610 or len(set(keys)) != len(keys):
        raise ValueError("Invalid raw inventory")
    return keys


def assemble():
    records = table_data()
    keys = paths_by_key()
    packets, hashes = [], []
    for index, key in enumerate(keys):
        packet = Path(f"runs/packets/{index:04d}.bin").read_bytes()
        hashes.append(packet[:32].hex())
        packets.append(np.frombuffer(packet[32:], dtype="<f4").reshape(125, 9))
    if len(set(hashes)) != len(keys):
        raise ValueError("Repeated original recording; check split for leakage.")
    ordered = [records[key] for key in keys]
    models = [row["model"] for row in ordered]
    path = OUTPUT / "h200.npz"
    np.savez_compressed(
        path, revision=REVISION, sha256=hashes, frames=np.stack(packets),
        ids=[f"{label}/{trace}" for label, trace in keys], model=models,
        group=[lineage(model) for model in models],
        task=[row["task"] for row in ordered], variant=[row["variant"] for row in ordered],
    )
    print(f"Saved {path}: {len(keys)} captures with unique source hashes")


if __name__ == "__main__":
    assemble()
