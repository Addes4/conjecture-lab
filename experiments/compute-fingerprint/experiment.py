"""Shared, run-level estimators for the two follow-up experiments."""

import json
from pathlib import Path

import numpy as np
from sklearn.ensemble import ExtraTreesClassifier


OUTPUT = Path("research")
SEED = 731


def write_result(filename, result):
    path = OUTPUT / filename
    path.write_text(json.dumps(result, allow_nan=False, separators=(",", ":")) + "\n")


def summaries(values, variation_only=False):
    """One feature row per recording; time is the middle axis."""
    mean = values.mean(axis=1)
    centered = values - mean[:, None, :]
    if variation_only:
        # Remove the physical level and express deviations in relative units.
        centered = centered / np.maximum(abs(mean[:, None, :]), 1e-9)
        values = centered
    columns = []
    if not variation_only:
        columns.append(mean)
    columns.extend([values.std(axis=1), values.min(axis=1), values.max(axis=1)])
    if values.shape[1] > 1:
        columns.append(np.abs(np.diff(values, axis=1)).mean(axis=1))
        products = centered[:, 1:] * centered[:, :-1]
        columns.append(products.sum(axis=1) / (np.square(centered).sum(axis=1) + 1e-20))
        power = np.abs(np.fft.rfft(centered, axis=1)[:, 1:]) ** 2
        mass = power / (power.sum(axis=1, keepdims=True) + 1e-20)
        entropy = -(mass * np.log(mass + 1e-20)).sum(axis=1)
        columns.append(entropy / np.log(max(2, power.shape[1])))
    return np.hstack(columns)


def classifier():
    return ExtraTreesClassifier(n_estimators=64, min_samples_leaf=2,
                                class_weight="balanced", random_state=SEED, n_jobs=1)


def votes(features, truth, train, test):
    if (train & test).any() or set(truth[train]) != {0, 1}:
        raise ValueError("Overlapping or incomplete binary training fold")
    model = classifier()
    model.fit(features[train], truth[train])
    return model.predict_proba(features[test])[:, 1]


def counts(truth, prediction):
    positive = truth == 1
    negative = truth == 0
    detected = int(np.sum(positive & (prediction == 1)))
    cleared = int(np.sum(negative & (prediction == 0)))
    training = int(positive.sum())
    inference = int(negative.sum())
    return {
        "training": training, "inference": inference, "detected": detected,
        "false": int(np.sum(negative & (prediction == 1))),
        "missed": int(np.sum(positive & (prediction == 0))),
        "abstained": int(np.sum(prediction == -1)),
        "balanced": round(0.5 * (detected / training + cleared / inference), 5),
    }
