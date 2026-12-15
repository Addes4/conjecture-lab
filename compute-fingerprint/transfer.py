"""Evaluate whole-run transfer on the controlled multi-GPU recordings."""

import gzip
import json

import numpy as np

from experiment import OUTPUT, counts, summaries, votes, write_result


DEVICES = ("A100-40GB", "H100", "L4")
CHANNELS = ("power", "gpu", "memory_busy", "clock")
FOLDS = ("seed", "device", "family", "both")


def validation_runs():
    runs = []
    for device in DEVICES:
        for seed in (101, 102, 103):
            path = OUTPUT / "validation" / f"{device}-{seed}.json.gz"
            with gzip.open(path) as source:
                block = json.load(source)
            conditions = {(run["family"], run["task"], run["batch"]) for run in block}
            if len(conditions) != 42 or len(block) != 42:
                raise ValueError(f"Incomplete or duplicated block: {path}")
            for run in block:
                if run["seed"] != seed or run["sku"] != device or len(run["samples"]) != 80:
                    raise ValueError(f"Wrong recording metadata: {path}")
                if device.split("-")[0] not in run["hardware"]["gpu"]:
                    raise ValueError(f"Unexpected device: {run['hardware']}")
                times = np.array([item["ms"] for item in run["samples"]])
                if np.any(abs(times - np.arange(1, 81) * 100) >= 100) or np.any(np.diff(times) <= 0):
                    raise ValueError(f"Timing error: {run['id']}")
            runs.extend(block)
    if len({run["id"] for run in runs}) != len(runs):
        raise ValueError("Duplicate run IDs")
    return runs


def folds(rows, mode):
    device = rows["sku"]
    family = rows["family"]
    if mode in ("seed", "device", "family"):
        key = "sku" if mode == "device" else mode
        for value in np.unique(rows[key]):
            test = rows[key] == value
            yield ~test, test
    elif mode == "both":
        for gpu in np.unique(device):
            for name in np.unique(family):
                train = (device != gpu) & (family != name)
                test = (device == gpu) & (family == name)
                yield train, test
    else:
        raise ValueError(mode)


def score(rows, features, mode):
    task = rows["task"]
    truth = (task == "training").astype(int)
    matched = np.isin(task, ("training", "batch"))
    prediction = np.full(len(task), -1)
    for train, test in folds(rows, mode):
        if (prediction[test] != -1).any():
            raise ValueError("Duplicate prediction")
        prediction[test] = votes(features, truth, train & matched, test) >= 0.5
    if (prediction == -1).any():
        raise ValueError("Incomplete predictions")
    result = counts(truth[matched], prediction[matched])
    result["by_task"] = {}
    for name in np.unique(task):
        selected = task == name
        result["by_task"][name] = [int(prediction[selected].sum()), int(selected.sum())]
    result["devices"] = {}
    for gpu in DEVICES:
        on_device = (rows["sku"] == gpu) & matched
        result["devices"][gpu] = counts(truth[on_device], prediction[on_device])
        for family in np.unique(rows["family"][matched]):
            selected = on_device & (rows["family"] == family)
            result["devices"][gpu][family] = counts(truth[selected], prediction[selected])
    return result


def run():
    runs = validation_runs()
    rows = {key: np.array([run[key] for run in runs]) for key in ("sku", "family", "seed", "task")}
    signals = np.array([[[reading[name] for name in CHANNELS] for reading in run["samples"]]
                        for run in runs])
    if not np.isfinite(signals).all():
        raise ValueError("Nonfinite telemetry")
    results = {}
    for start in (0, 20):
        for factor in (1, 2, 4, 8):
            stop = start + (80 - start) // factor * factor
            shape = (len(runs), -1, factor, len(CHANNELS))
            values = signals[:, start:stop].reshape(shape).mean(axis=2)
            for kind in ("absolute", "relative"):
                features = summaries(values, variation_only=kind == "relative")
                key = f"{kind}-{start}-{factor * 100}"
                results[key] = {mode: score(rows, features, mode) for mode in FOLDS}
                print(key, [result["balanced"] for result in results[key].values()], flush=True)
    write_result("transfer.json", results)


if __name__ == "__main__":
    run()
