"""Measure dropped cross terms and evaluate only donor-disjoint panel references."""

import numpy as np

from aggregate import SIZES, background_plan
from corpus import lineage
from experiment import OUTPUT, counts, write_result
from invariant import two_scales
from meter_study import holdout, meter_features


def donor_sets(seed, n):
    return [{index, *[donor for donor, _ in background_plan(seed, index)[:n - 1]]}
            for index in range(10)]


def disjoint(models, position):
    observations, references, groups, labels = [], [], [], []
    size = SIZES[position]
    for name, seed, values in models:
        sources = donor_sets(seed, size)
        for index, donors in enumerate(sources):
            eligible = [i for i, other in enumerate(sources) if donors.isdisjoint(other)]
            if not eligible:
                continue
            for task in range(3):
                # Use the first eligible match deterministically; no score-based selection.
                references.append(values[position, 0, eligible[0]])
                observations.append(values[position, task, index])
                groups.append(lineage(name))
                labels.append(int(task != 0))
    if not observations:
        return None
    truth = np.array(labels)
    features = meter_features(np.array(observations))
    reference = meter_features(np.array(references))
    result = {}
    for method, matrix in (("blind", features), ("matched", features - reference)):
        scores = holdout(matrix, truth, np.array(groups), np.where(truth, "training", "inference"))
        result[method] = counts(truth, scores >= 0.5)
    ratio = two_scales(np.array(observations)) - two_scales(np.array(references))
    result["scalar"] = counts(truth, ratio > np.log(1.05))
    return result


def cross_terms(direct, shortcut):
    measured = direct.astype(float).reshape(-1, 25, 5)
    approx = shortcut.astype(float).reshape(-1, 25, 5)
    delta = measured - approx
    # Normalize by each panel's average band energy, not its smallest frame.
    normalized = delta / np.maximum(approx.mean(axis=1, keepdims=True), 1e-20)
    fluctuation = np.sqrt((normalized**2).mean(axis=1))
    return {
        "median_rms": np.median(fluctuation, axis=0).tolist(),
        "mean_signed": normalized.mean(axis=(0, 1)).tolist(),
    }


def run():
    direct, shortcut, models = [], [], []
    for path in sorted((OUTPUT / "mixtures").glob("*.npz")):
        with np.load(path) as archive:
            models.append((str(archive["model"]), int(archive["seed"]), archive["direct"]))
            direct.append(archive["direct"])
            shortcut.append(archive["shortcut"])
    with np.load(OUTPUT / "replication.npz") as archive:
        external = {key: archive[key].reshape(10, 4, 2, 10, 25, 5, 5).mean(axis=-2)
                    for key in ("direct", "shortcut")}
    results = {}
    for i, size in enumerate(SIZES):
        matched = disjoint(models, i)
        results[size] = {
            "matched": matched,
            "original": cross_terms(np.stack(direct)[:, i], np.stack(shortcut)[:, i]),
            "replication": cross_terms(external["direct"][:, i], external["shortcut"][:, i]),
        }
        print(size, matched)
    print("Eight source cross terms:", results[8])
    write_result("audit.json", results)


if __name__ == "__main__":
    run()
