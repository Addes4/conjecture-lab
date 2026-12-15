"""Exploratory gain invariance and independent single-source reference checks."""

import numpy as np

from aggregate import SIZES, background_plan
from corpus import lineage
from experiment import OUTPUT, counts, summaries, write_result
from meter_study import holdout
from transport import normalize_against_other_bank, transmitted


def log_contrast(values):
    logged = np.log(np.maximum(values, 1e-20))
    return logged - logged.mean(axis=-1, keepdims=True)


def two_scales(values):
    # Exploratory contrast suggested by the five replication subjects.
    average = values.mean(axis=-2, dtype=float)
    return np.log(average[..., 3] / average[..., 1])


def evaluate(test, reference, group, truth):
    features = summaries(log_contrast(test))
    normalized = features - reference
    task = np.where(truth == 1, "training", "inference")
    result = {}
    for key, matrix in (("blind", features), ("referenced", normalized)):
        scores = holdout(matrix, truth, group, task)
        result[key] = counts(truth, scores >= 0.5)
    return result


def external(panel, kind):
    values = transmitted(panel.reshape(-1, 125, 5), kind)
    truth = np.tile(np.repeat([0, 1], 10), 10)
    groups = np.repeat(np.arange(5), 40)
    features = summaries(log_contrast(values)).reshape(5, 2, 2, 10, -1)
    difference = normalize_against_other_bank(features)
    reference = (features - difference).reshape(len(values), -1)
    result = evaluate(values, reference, groups, truth)
    contrast = two_scales(values).reshape(5, 2, 2, 10, 1)
    scores = normalize_against_other_bank(contrast).ravel()
    result["scalar"] = counts(truth, scores > np.log(1.05))
    return result


def original():
    """Only use single-source references with no focal or background donors."""
    models = []
    for path in sorted((OUTPUT / "mixtures").glob("*.npz")):
        with np.load(path, allow_pickle=False) as archive:
            models.append((str(archive["model"]), int(archive["seed"]), archive["direct"]))
    if len(models) != 17:
        raise ValueError("Missing model recordings")
    truth = np.tile(np.repeat([0, 1, 1], 10), len(models))
    groups = np.repeat([lineage(name) for name, _, _ in models], 30)
    result = {}
    for position, size in enumerate(SIZES):
        panels, references, scalars = [], [], []
        for _, seed, data in models:
            baseline = data[0, 0].astype(float)
            features = summaries(log_contrast(baseline))
            contrasts = two_scales(baseline)
            for condition in range(3):
                for index in range(10):
                    used = {index}
                    used.update(donor for donor, _ in background_plan(seed, index)[:size - 1])
                    unused = sorted(set(range(10)) - used)
                    panel = data[position, condition, index].astype(float)
                    panels.append(panel)
                    references.append(np.median(features[unused], axis=0))
                    scalars.append(two_scales(panel) - np.median(contrasts[unused]))
        row = evaluate(np.stack(panels), np.stack(references), groups, truth)
        row["scalar"] = counts(truth, np.array(scalars) > np.log(1.05))
        result[size] = row
    return result


if __name__ == "__main__":
    results = {"original": original()}
    with np.load(OUTPUT / "replication.npz", allow_pickle=False) as source:
        for kind in ("coarse", "packed"):
            results[kind] = {size: external(source["direct"][:, i], kind) for i, size in enumerate(SIZES)}
    for campaign, entries in results.items():
        print(campaign)
        for n, row in entries.items():
            print(n, {key: stats["balanced"] for key, stats in row.items()})
    write_result("invariant.json", results)
