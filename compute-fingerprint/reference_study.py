"""Exploratory falsification tests: is matched inference enrollment portable?"""

import itertools

import numpy as np

from corpus import lineage
from experiment import OUTPUT, classifier, counts, summaries, write_result
from meter_study import holdout, meter_features
from probe import packets
from transfer import CHANNELS, score, validation_runs
from transport import normalize_against_other_bank, transmitted


def panel_features(inputs, kind):
    rows = inputs.reshape(-1, 125, 5)
    values = transmitted(rows, kind)
    return meter_features(values).reshape(5, 2, 2, 10, -1)


def reference_conditions(features, inputs, kind):
    """Change only the held-out reference or observation; training stays clean."""
    conditions = {"matched": normalize_against_other_bank(features)}
    reference = np.median(features[:, ::-1, 0], axis=2)[:, :, None, None, :]
    for gain in (0.90, 0.95, 0.98, 0.99, 1.01, 1.02, 1.05, 1.10):
        shifted = panel_features(inputs * gain**2, kind)
        conditions[f"gain-{gain}"] = shifted - reference
    for count in (1, 3, 5):
        # Each index serves equally often as the first enrollment panel.
        for offset in range(10):
            indices = (offset + np.arange(count)) % 10
            sample = np.take(features[:, ::-1, 0], indices, axis=2)
            center = np.median(sample, axis=2)
            conditions[f"size-{count}-{offset}"] = features - center[:, :, None, None, :]
    for count in (1, 3, 5, 7, 10):
        for offset in range(10):
            reference_set = features[:, ::-1, 0].copy()
            indices = (offset + np.arange(count)) % 10
            reference_set[:, :, indices] = features[:, ::-1, 1][:, :, indices]
            center = np.median(reference_set, axis=2)
            conditions[f"impure-{count}-{offset}"] = features - center[:, :, None, None, :]
    return conditions


def mismatch(features, truth):
    """Exclude both target and reference identities for every wrong-reference check."""
    aligned = normalize_against_other_bank(features)
    reference = np.median(features[:, ::-1, 0], axis=2)[:, :, None, None, :]
    results = []
    for target, other in itertools.permutations(range(5), 2):
        fit = [index for index in range(5) if index not in (target, other)]
        forest = classifier()
        forest.fit(aligned[fit].reshape(120, -1), np.tile(truth, 3))
        for_wrong = features[target] - reference[other]
        predictions = []
        for values in (aligned[target], for_wrong):
            scores = forest.predict_proba(values.reshape(40, -1))[:, 1]
            predictions.append(counts(truth, scores >= 0.5))
        results.append({"target": target, "other": other, "clean": predictions[0], "wrong": predictions[1]})
    return results


def challenge(inputs, kind):
    features = panel_features(inputs, kind)
    conditions = reference_conditions(features, inputs, kind)
    outcomes = {name: [] for name in conditions}
    truth = np.tile(np.repeat([0, 1], 10), 2)
    for target in range(5):
        train = np.delete(conditions["matched"], target, axis=0)
        forest = classifier()
        forest.fit(train.reshape(160, -1), np.tile(truth, 4))
        test_matrix = np.concatenate([item[target].reshape(40, -1) for item in conditions.values()])
        votes = forest.predict_proba(test_matrix)[:, 1].reshape(len(conditions), 40)
        for name, row in zip(conditions, votes):
            outcomes[name].extend(row >= 0.5)
    result = {name: counts(np.tile(truth, 5), np.array(calls)) for name, calls in outcomes.items()}
    result["mismatch"] = mismatch(features, truth)
    return result


def enrollment_source():
    """Original public corpus: five disjoint inference recordings as a reference."""
    with np.load(OUTPUT / "h200.npz", allow_pickle=False) as archive:
        data = dict(archive)
    ids = data["ids"]
    selected = np.array([any(token in name for token in ("_training_full_", "_inference_")) for name in ids])
    model = data["model"][selected]
    truth = (data["task"][selected] == "training").astype(int)
    bank = np.array([int(name.split("/")[-1]) // 5 for name in ids[selected]])
    groups = np.array([lineage(name) for name in model])
    result = {}
    for kind in ("coarse", "packed"):
        scaled = packets(data["frames"][selected], "scales", 25)
        features = meter_features(transmitted(scaled, kind))
        relative = np.empty_like(features)
        for index, name in enumerate(model):
            reference = (model == name) & (bank != bank[index]) & (truth == 0)
            if reference.sum() != 5:
                raise ValueError("Unbalanced reference bank")
            relative[index] = features[index] - np.median(features[reference], axis=0)
        for mode, values in (("blind", features), ("enrolled", relative)):
            votes = holdout(values, truth, groups, data["task"][selected])
            result[f"{kind}-{mode}"] = counts(truth, votes >= 0.5)
    return result


def enrollment_devices():
    """A same-batch reference from a different session vs the other batch size."""
    runs = [run for run in validation_runs() if run["task"] in ("batch", "training")]
    inputs = np.array([[[sample[key] for key in CHANNELS] for sample in run["samples"]] for run in runs])
    features = summaries(inputs)
    rows = {key: np.array([run[key] for run in runs]) for key in ("seed", "family", "sku", "task", "batch")}
    result = {}
    for kind in ("blind", "enrolled", "wrong_batch"):
        values = features.copy()
        if kind != "blind":
            for index, run in enumerate(runs):
                reference = (rows["task"] == "batch") & (rows["seed"] != run["seed"])
                reference &= (rows["sku"] == run["sku"]) & (rows["family"] == run["family"])
                reference &= (rows["batch"] == run["batch"]) == (kind == "enrolled")
                if reference.sum() != 2:
                    raise ValueError("Unexpected reference count")
                values[index] -= np.median(features[reference], axis=0)
        # No seed-only split: in that design the references would cross the fold.
        for mode in ("device", "family", "both"):
            result[f"{mode}-{kind}"] = score(rows, values, mode)
    return result


def study():
    with np.load(OUTPUT / "replication.npz", allow_pickle=False) as archive:
        inputs = archive["direct"][:, -1]
    results = {"original": enrollment_source(), "gpu": enrollment_devices()}
    for experiment, items in results.items():
        print(experiment, {name: row["balanced"] for name, row in items.items()})
    for kind in ("coarse", "packed"):
        values = challenge(inputs, kind)
        results[kind] = values
        print(kind, {k: v["balanced"] for k, v in values.items() if k.startswith(("matched", "gain"))})
        for label in ("clean", "wrong"):
            print(label, np.mean([item[label]["balanced"] for item in values["mismatch"]]))
        for prefix in ("size-1-", "size-3-", "size-5-", "impure-1-", "impure-3-", "impure-5-", "impure-7-", "impure-10-"):
            rates = [row["balanced"] for key, row in values.items() if key.startswith(prefix)]
            print(prefix, np.mean(rates), min(rates), max(rates))
    write_result("reference.json", results)


if __name__ == "__main__":
    study()
