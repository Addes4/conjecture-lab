"""Construct comparable scale measurements from Kimpson's public replication set."""

import hashlib
import io
import json
from pathlib import Path
import tarfile

import numpy as np
from scipy.signal import resample_poly


CHECKSUMS = {"dataset.tar": "7521bc30fa2a4c0d8955b4bd57c392af",
             "results-replication.tar": "b67e40e4a63351e9f4edb0e16fa75b70"}
SIZES = (1, 2, 4, 8)


def read_signals(root):
    for name, checksum in CHECKSUMS.items():
        with (root / name).open("rb") as stream:
            if hashlib.file_digest(stream, "md5").hexdigest() != checksum:
                raise ValueError(f"Wrong version or incomplete {name}")
    with tarfile.open(root / "dataset.tar") as metadata:
        index = json.load(metadata.extractfile("dataset/index.json"))["captures"]
    entries = [entry for entry in index if entry["family"] == "replication"]
    entries.sort(key=lambda entry: entry["capture_id"])
    if len(entries) != 300 or len({entry["raw_sha256"] for entry in entries}) != 300:
        raise ValueError("Unexpected replication archive")
    waves = np.empty((300, 781250), dtype=np.float32)
    with tarfile.open(root / "results-replication.tar") as data:
        for i, row in enumerate(entries):
            raw = data.extractfile(row["raw_path"]).read()
            if hashlib.sha256(raw).hexdigest() != row["raw_sha256"] or row["status"] != "usable":
                raise ValueError(row["capture_id"])
            if row["sample_interval_s"] != 5.0048e-6 or row["n_samples"] < 999041:
                raise ValueError("Unexpected sampling grid")
            samples = np.frombuffer(raw, dtype=row["dtype"])[:999041].astype(float)
            current = (samples - samples.mean()) * row["counts_to_amperes"]
            # 156250 Hz * 5.0048 µs = 391 / 500. Retain the first five seconds.
            waves[i] = resample_poly(current, 391, 500)[:781250]
    return entries, waves


def scales(wave):
    blocks = wave.reshape(125, 6250)
    energy = (blocks**2).mean(axis=1, dtype=float)
    details = []
    for factor in (2, 5, 5, 5, 5, 5):
        blocks = blocks.reshape(125, -1, factor).mean(axis=2)
        reduced = (blocks**2).mean(axis=1, dtype=float)
        details.append(np.maximum(0, energy - reduced))
        energy = reduced
    return np.stack([*details[:4], details[4] + details[5]], axis=1).astype(np.float32)


def panels(waves, seed):
    """Two conditions × ten donor-disjoint-from-other-bank focal replicates."""
    original = np.stack([scales(wave) for condition in waves for wave in condition])
    original = original.reshape(2, 10, 125, 5)
    direct = np.empty((4, 2, 10, 125, 5), dtype=np.float32)
    shortcut = np.empty_like(direct)
    for index in range(10):
        rng = np.random.default_rng([seed, index])
        donors = iter(rng.permutation(np.delete(np.arange(10), index)))
        background = np.zeros_like(waves[0, index])
        pooled = np.zeros((125, 5))
        count = 1
        for position, size in enumerate(SIZES):
            while count < size:
                donor = next(donors)
                offset = int(rng.integers(1, 125))
                background += np.roll(waves[0, donor], offset * 6250)
                pooled += np.roll(original[0, donor], offset, axis=0)
                count += 1
            for task in (0, 1):
                direct[position, task, index] = scales((background + waves[task, index]) / size)
                shortcut[position, task, index] = (pooled + original[task, index]) / size**2
    return direct, shortcut


def build(root):
    entries, waves = read_signals(root)
    labels = np.array([row["class"] for row in entries])
    subjects = np.array([row["subject"] for row in entries])
    names = np.unique(subjects[labels == "training"])
    direct, shortcut = [], []
    for i, name in enumerate(names):
        selected = [waves[(subjects == name) & (labels == task)] for task in ("inference", "training")]
        banks = np.stack(selected).reshape(2, 2, 10, -1)
        for bank in range(2):
            measured, approximation = panels(banks[:, bank], 731 + 2 * i + bank)
            direct.append(measured)
            shortcut.append(approximation)
    buffer = io.BytesIO()
    np.savez_compressed(
        buffer, names=names, direct=direct, shortcut=shortcut,
        control=np.stack([scales(wave) for wave in waves[labels == "non-ai"]]),
        ids=[row["capture_id"] for row in entries], hashes=[row["raw_sha256"] for row in entries],
    )
    return buffer.getvalue()


if __name__ == "__main__":
    Path("research/replication.npz").write_bytes(build(Path("runs/zenodo")))
