"""Post-plan ablations of sensor gain, time order, lineage influence and thresholds."""

import numpy as np

from experiment import OUTPUT, SEED, counts, summaries, write_result
from meter_study import holdout, labels, meter_features, performance
from probe import packets


def evaluate(corpus, features):
    truth = labels(corpus["task"])
    scores = holdout(features, truth, corpus["group"], corpus["task"])
    return performance(corpus, scores)


def run():
    with np.load(OUTPUT / "h200.npz", allow_pickle=False) as archive:
        corpus = dict(archive)
    frames = corpus["frames"]
    scales = packets(frames, "scales", 5).astype(float)
    fractions = scales / np.maximum(scales.sum(axis=2, keepdims=True), 1e-20)
    both = np.concatenate([scales, fractions], axis=2)
    rng = np.random.default_rng(SEED)
    shuffled = np.stack([rng.permutation(record, axis=0) for record in scales])
    ablations = {
        "raw_energy": summaries(scales),
        "fractions_only": summaries(fractions),
        "unordered": np.hstack([both.mean(axis=1), both.std(axis=1),
                                both.min(axis=1), both.max(axis=1)]),
        "shuffled": meter_features(shuffled),
        "trim_first_second": meter_features(scales[:, 5:]),
    }
    result = {}
    for name, features in ablations.items():
        result[name] = evaluate(corpus, features)
        print(name, result[name]["balanced"], result[name]["worst"], flush=True)
    truth = labels(corpus["task"])
    scores = holdout(meter_features(scales), truth, corpus["group"], corpus["task"])
    binary = truth >= 0
    result["selective"] = {}
    for threshold in (0.5, 0.6, 0.7, 0.8, 0.9, 0.95, 0.99):
        calls = np.full(len(scores), -1)
        calls[scores <= 1 - threshold] = 0
        calls[scores >= threshold] = 1
        summary = counts(truth[binary], calls[binary])
        summary["non_ai_abstained"] = int(np.sum((corpus["task"] == "other") & (calls == -1)))
        result["selective"][str(threshold)] = summary
        print(threshold, summary)
    write_result("sensitivity.json", result)


if __name__ == "__main__":
    run()
