"""Probe ablations, genuine-only lineage holdouts and sequential rejection."""

import argparse

import numpy as np

from corpus import lineage, table_data
from experiment import OUTPUT, SEED, counts, summaries, votes, write_result
from probe import RATE, packets


def labels(task):
    truth = np.full(len(task), -1)
    truth[task == "training"] = 1
    truth[task == "inference"] = 0
    return truth


def holdout(features, truth, groups, tasks):
    prediction = np.full(len(groups), np.nan)
    genuine = truth >= 0
    for group in np.unique(groups[genuine]):
        test = (groups == group) & (tasks != "other")
        train = genuine & (groups != group)
        prediction[test] = votes(features, truth, train, test)
    controls = tasks == "other"
    if controls.any():
        prediction[controls] = votes(features, truth, genuine, controls)
    if not np.isfinite(prediction).all():
        raise ValueError("Not all captures received an out-of-fold vote")
    return prediction


def performance(corpus, scores):
    group, task = corpus["group"], corpus["task"]
    truth = labels(task)
    calls = (scores >= 0.5).astype(int)
    binary = truth >= 0
    result = counts(truth[binary], calls[binary])
    result["lineages"] = {}
    for name in np.unique(group[binary]):
        mask = binary & (group == name)
        result["lineages"][name] = counts(truth[mask], calls[mask])
    result["worst"] = min(item["balanced"] for item in result["lineages"].values())
    result["controls_called_training"] = int(calls[task == "other"].sum())
    result["stress_detected"] = int(calls[task == "adversarial"].sum())
    result["by_variant"] = {}
    for variant in np.unique(corpus["variant"]):
        if variant:
            selected = calls[corpus["variant"] == variant]
            result["by_variant"][variant] = [int(selected.sum()), len(selected)]
    return result


def published():
    records = list(table_data().values())
    corpus = {
        "task": np.array([row["task"] for row in records]),
        "variant": np.array([row["variant"] for row in records]),
        "group": np.array([lineage(row["model"]) for row in records]),
    }
    truth = labels(corpus["task"])
    results = []
    for depth in range(9):
        features = np.array([row["features"][depth] for row in records])
        scores = holdout(features, truth, corpus["group"], corpus["task"])
        results.append({"hz": RATE / (2**depth), **performance(corpus, scores)})
    write_result("published.json", results)
    print("Published features:", [item["balanced"] for item in results])


def meter_features(readings):
    values = readings.astype(np.float64)
    if values.shape[2] > 1:
        fractions = values / np.maximum(values.sum(axis=2, keepdims=True), 1e-20)
        values = np.concatenate([values, fractions], axis=2)
    return summaries(values)


def paired_dispersion(scales, rms):
    groups = sorted(scales["lineages"])
    gain = np.array([scales["lineages"][name]["balanced"] - rms["lineages"][name]["balanced"]
                     for name in groups])
    draws = np.random.default_rng(SEED).choice(gain, size=(20_000, len(gain)))
    return {
        "lineages": groups, "deltas": gain.round(5).tolist(),
        "mean": float(gain.mean()), "improved": int((gain > 0).sum()),
        "percentiles": np.quantile(draws.mean(axis=1), [0.025, 0.975]).tolist(),
    }


def placebo(corpus, features, repeats=39):
    truth = labels(corpus["task"])
    genuine = truth >= 0
    rng = np.random.default_rng(SEED)
    outcomes = []
    for _ in range(repeats):
        shuffled = truth.copy()
        for name in np.unique(corpus["model"][genuine]):
            selected = genuine & (corpus["model"] == name)
            shuffled[selected] = rng.permutation(truth[selected])
        scores = holdout(features[genuine], shuffled[genuine], corpus["group"][genuine],
                         corpus["task"][genuine])
        outcomes.append(counts(shuffled[genuine], scores >= 0.5)["balanced"])
    return outcomes


def rank_paths(scores, truth, groups, target):
    """One calibration score per *other* lineage, including every scheduled look."""
    calibration = np.unique(groups[groups != target])
    test = groups == target
    paths = []
    for label in (0, 1):
        contrary = scores if label == 0 else 1 - scores
        maxima = [contrary[(groups == group) & (truth == label)].max() for group in calibration]
        running = np.maximum.accumulate(contrary[test], axis=1)
        above = np.array(maxima)[:, None, None] >= running[None, :, :]
        paths.append((1 + above.sum(axis=0)) / (len(calibration) + 1))
    return np.stack(paths, axis=2)


def first_call(allowed):
    """Stop only when exactly one class remains in the set."""
    singleton = allowed.sum(axis=2) == 1
    first = singleton.argmax(axis=1)
    decided = singleton.any(axis=1)
    prediction = allowed[np.arange(len(first)), first].argmax(axis=1)
    return np.where(decided, prediction, -1), np.where(decided, first + 1, 0)


def stopping_metrics(truth, allowed):
    calls, when = first_call(allowed)
    result = counts(truth, calls)
    result["decisions"] = np.bincount(when, minlength=6).tolist()
    return result


def stopping(corpus, prefixes):
    group = corpus["group"]
    truth = labels(corpus["task"])
    order = np.random.default_rng(SEED).permutation(np.unique(group[truth >= 0]))
    train = (truth >= 0) & np.isin(group, order[:4])
    test = (truth >= 0) & np.isin(group, order[4:])
    scores = np.stack([votes(features, truth, train, test) for features in prefixes], axis=1)
    ranks = np.empty((*scores.shape, 2))
    for target in order[4:]:
        selected = group[test] == target
        ranks[selected] = rank_paths(scores, truth[test], group[test], target)
    ordinary = np.stack([scores <= 0.1, scores >= 0.9], axis=2)
    result = {
        "fit": order[:4].tolist(), "evaluation": order[4:].tolist(),
        "naive": stopping_metrics(truth[test], ordinary),
        "rank10": stopping_metrics(truth[test], ranks > 0.10),
        "rank05": stopping_metrics(truth[test], ranks > 0.05),
    }
    # Keep the complete independent-fit paths so a reader can audit any crossing.
    paths = {}
    for index, name in enumerate(corpus["ids"][test]):
        paths[name] = {"vote": scores[index].tolist(), "ranks": ranks[index].tolist()}
    write_result("stopping.json", paths)
    return result


def study():
    with np.load(OUTPUT / "h200.npz", allow_pickle=False) as archive:
        corpus = dict(archive)
    truth = labels(corpus["task"])
    results = {}
    replay = []
    for kind in ("mean", "rms", "scales"):
        for hz in (1, 5, 25):
            readings = packets(corpus["frames"], kind, hz)
            prefixes = [meter_features(readings[:, :second * hz]) for second in range(1, 6)]
            paths = [holdout(features, truth, corpus["group"], corpus["task"]) for features in prefixes]
            key = f"{kind}-{hz}"
            results[key] = [performance(corpus, scores) for scores in paths]
            print(key, [item["balanced"] for item in results[key]], flush=True)
            if key == "scales-5":
                primary = prefixes
                for index, name in enumerate(corpus["ids"]):
                    replay.append({
                        "id": name, "group": corpus["group"][index], "task": corpus["task"][index],
                        "scores": [round(float(path[index]), 5) for path in paths],
                        "energy": readings[index].round(2).tolist(),
                    })
    gain = paired_dispersion(results["scales-5"][-1], results["rms-25"][-1])
    result = {"meters": results, "contrast": gain, "stopping": stopping(corpus, primary),
              "placebo": placebo(corpus, primary[-1])}
    write_result("meter.json", result)
    write_result("replay.json", replay)
    print("Contrast:", gain)
    print("Stopping:", result["stopping"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--published", action="store_true", help="Reanalyze published feature tables")
    args = parser.parse_args()
    if args.published:
        published()
    else:
        study()
