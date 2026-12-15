"""Test the compressed meter and enrollment on a second acquisition campaign."""

import numpy as np

from codec import round_trip
from experiment import OUTPUT, counts, summaries, votes, write_result
from meter_study import holdout, labels, meter_features
from probe import packets


SIZES = (1, 2, 4, 8)


def normalize_against_other_bank(features):
    """Layout: [model, bank, task, replicate, feature]. Index 0 is inference."""
    reference = np.median(features[:, :, 0], axis=2)
    return features - reference[:, ::-1, None, None, :]


def transmitted(values, kind):
    if kind == "packed":
        return round_trip(values)
    if kind == "coarse":
        return values.reshape(len(values), 25, 5, 5).mean(axis=2, dtype=float).astype(np.float32)
    raise ValueError(kind)


def by_subject(panel, names, kind, enrolled):
    rows = panel.reshape(-1, 125, 5)
    features = meter_features(transmitted(rows, kind))
    if enrolled:
        features = normalize_against_other_bank(features.reshape(len(names), 2, 2, 10, -1))
        features = features.reshape(len(rows), -1)
    group = np.repeat(names, 40)
    truth = np.tile(np.repeat([0, 1], 10), len(names) * 2)
    scores = holdout(features, truth, group, np.where(truth, "training", "inference"))
    result = counts(truth, scores >= 0.5)
    result["subjects"] = {}
    for name in names:
        chosen = group == name
        result["subjects"][name] = counts(truth[chosen], scores[chosen] >= 0.5)
    return result


def matched_features(values, method):
    # Drop the highest band: the front ends differ above the shared passband.
    lower = values[:, :, 1:].astype(float)
    if method == "relative":
        return summaries(lower, variation_only=True)
    if method == "fractions":
        ratios = lower / np.maximum(lower.sum(axis=2, keepdims=True), 1e-20)
        return summaries(ratios)
    raise ValueError(method)


def cross_campaign(external, original):
    target = external["direct"][:, 0].reshape(-1, 125, 5)
    source_truth = labels(original["task"])
    source = packets(original["frames"][source_truth >= 0], "scales", 25)
    target_truth = np.tile(np.repeat([0, 1], 10), len(external["names"]) * 2)
    all_rows = np.concatenate([source, target, external["control"]])
    truth = np.concatenate([source_truth[source_truth >= 0], target_truth, np.full(100, -1)])
    train = np.arange(len(truth)) < len(source)
    results = {}
    for kind in ("coarse", "packed"):
        for method in ("relative", "fractions"):
            features = matched_features(transmitted(all_rows, kind), method)
            calls = votes(features, truth, train, ~train) >= 0.5
            result = counts(target_truth, calls[:len(target)])
            result["control_training"] = int(calls[len(target):].sum())
            result["subjects"] = {}
            for index, name in enumerate(external["names"]):
                span = slice(index * 40, (index + 1) * 40)
                result["subjects"][name] = counts(target_truth[span], calls[span])
            results[f"{kind}-{method}"] = result
    return results


def study():
    with np.load(OUTPUT / "replication.npz", allow_pickle=False) as data:
        external = dict(data)
    with np.load(OUTPUT / "h200.npz", allow_pickle=False) as data:
        original = dict(data)
    if set(original["sha256"]) & set(external["hashes"]):
        raise ValueError("Shared files across acquisition campaigns")
    np.testing.assert_allclose(external["direct"][:, 0], external["shortcut"][:, 0], rtol=1e-6)
    results = {"cross": cross_campaign(external, original), "panels": {}}
    for label, stats in results["cross"].items():
        print(label, stats["balanced"], stats["detected"], stats["false"], stats["control_training"])
    for sensor in ("direct", "shortcut"):
        for kind in ("coarse", "packed"):
            for enrolled in (False, True):
                name = f"{sensor}-{kind}-{'reference' if enrolled else 'blind'}"
                scores = {}
                for position, size in enumerate(SIZES):
                    panel = external[sensor][:, position]
                    scores[size] = by_subject(panel, external["names"], kind, enrolled)
                results["panels"][name] = scores
                print(name, [row["balanced"] for row in scores.values()])
    write_result("transport.json", results)


if __name__ == "__main__":
    study()
