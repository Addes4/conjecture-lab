"""Negative control: can a classifier identify the equipment with all levels erased?"""

import numpy as np

from experiment import classifier, write_result
from transfer import CHANNELS, DEVICES, validation_runs


def repeats(values):
    """One number per channel. Neither magnitudes nor directions of changes survive."""
    return (np.diff(values, axis=1) == 0).mean(axis=1)


def leave_seed_and_family(features, target, seeds, families):
    predicted = np.full(len(target), -1)
    for seed in np.unique(seeds):
        for family in np.unique(families):
            train = (seeds != seed) & (families != family)
            test = (seeds == seed) & (families == family)
            model = classifier()
            model.fit(features[train], target[train])
            predicted[test] = model.predict(features[test])
    if (predicted < 0).any():
        raise ValueError("Missing held-out predictions")
    return {
        "correct": int((predicted == target).sum()), "total": len(target),
        "confusion": [[int(((predicted == column) & (target == row)).sum())
                       for column in np.unique(target)] for row in np.unique(target)],
    }


def run():
    runs = [run for run in validation_runs() if run["task"] in ("training", "batch")]
    devices = np.array([DEVICES.index(run["sku"]) for run in runs])
    seeds = np.array([run["seed"] for run in runs])
    families = np.array([run["family"] for run in runs])
    task = np.array([int(run["task"] == "training") for run in runs])
    values = np.array([[[sample[name] for name in CHANNELS] for sample in run["samples"]] for run in runs])
    features = repeats(values)
    result = {
        "device_order": DEVICES, "channels": CHANNELS,
        "equal": {sku: features[devices == i].mean(axis=0).tolist() for i, sku in enumerate(DEVICES)},
    }
    for name, matrix in (("all", features), ("no_clock", features[:, :3]),
                         ("utilization", features[:, 1:3])):
        result[name] = {
            "device": leave_seed_and_family(matrix, devices, seeds, families),
            "task": leave_seed_and_family(matrix, task, seeds, families),
        }
    print(result)
    write_result("machine.json", result)


if __name__ == "__main__":
    run()
