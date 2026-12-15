"""Evaluate complete studies using leave-one-model-family-out folds."""

import argparse
import json
from pathlib import Path
from statistics import median

import numpy as np

from models import BOUND, MAX_ERROR, METHODS, UNKNOWN, WINDOW, fit, trajectory


LABELS = {
    "training": "Training", "fine_tuning": "Training",
    "batch": "Inference", "generation": "Inference",
    "scientific": "Control", "mixed": "Control",
}
FACTORS = (1, 2, 4, 8)


def load(path):
    with path.open() as source:
        runs = [json.loads(line) for line in source if line.strip()]
    if not runs or len({run["id"] for run in runs}) != len(runs):
        raise ValueError("Expected a nonempty study with unique run IDs.")
    reference = runs[0]
    size = len(reference["samples"])
    if size < WINDOW * max(FACTORS) or size % max(FACTORS):
        raise ValueError("Expected at least 64 samples in multiples of eight.")
    keys = set(reference["samples"][0])
    pairs = {}
    for run in runs:
        if any(run[key] != reference[key] for key in ("interval_ms", "hardware", "batch")):
            raise ValueError("Use a separate study for each device, batch size and native cadence.")
        samples = run["samples"]
        if len(samples) != size or any(set(row) != keys for row in samples):
            raise ValueError("Inconsistent sample count or sensor set.")
        if not np.isfinite([list(row.values()) for row in samples]).all():
            raise ValueError("Nonfinite measurement.")
        actual = np.array([row["ms"] for row in samples])
        target = np.arange(1, size + 1) * run["interval_ms"]
        if np.any(np.diff(actual) <= 0) or np.any(abs(actual - target) >= run["interval_ms"]):
            raise ValueError("Irregular sampling or missing observations.")
        run["truth"] = LABELS[run["task"]]
        if run["truth"] != "Control":
            key = (run["family"], run["seed"])
            pairs.setdefault(key, set()).add(run["task"])
    if len({family for family, _ in pairs}) < 2:
        raise ValueError("Need at least two model families.")
    if any(not {"batch", "training"} <= tasks for tasks in pairs.values()):
        raise ValueError("Missing matched training and batch runs.")
    return runs


def coarsen(values, factor):
    return values.reshape(len(values) // factor, factor, -1).mean(axis=1)


def signals(run, channels, factor, period):
    raw = np.array([[row[name] for name in channels] for row in run["samples"]])
    values = coarsen(raw, factor)
    count = len(values)
    window = np.hanning(count)[:, None]
    centered = values - values.mean(axis=0)
    amplitude = np.abs(np.fft.rfft(centered * window, axis=0)) * 2 / window.sum()
    if count % 2 == 0:
        amplitude[-1] *= 0.5
    return {
        "time": dict(zip(channels, values.T.round(5).tolist())),
        "frequency": dict(zip(channels, amplitude[1:].T.round(5).tolist())),
        "hz": np.fft.rfftfreq(count, period / 1000)[1:].tolist(),
    }


def split(runs, family):
    train = [run for run in runs if run["family"] != family and run["truth"] != "Control"]
    test = [run for run in runs if run["family"] == family]
    return train, test


def summarize(results, period):
    actual = [truth for truth, _, _ in results]
    binary = [(truth, prediction) for truth, prediction, _ in results if truth != "Control"]
    times = [count * period for truth, prediction, count in results
             if truth != "Control" and prediction != UNKNOWN]
    return {
        "training": actual.count("Training"), "inference": actual.count("Inference"),
        "controls": actual.count("Control"),
        "correct": sum(truth == prediction for truth, prediction in binary),
        "misses": binary.count(("Training", "Inference")),
        "false_alarms": binary.count(("Inference", "Training")),
        "abstained": sum(prediction == UNKNOWN for _, prediction in binary),
        "training_abstained": binary.count(("Training", UNKNOWN)),
        "rejected": sum(truth == "Control" and prediction == UNKNOWN
                        for truth, prediction, _ in results),
        "median_decision_ms": median(times) if times else None,
    }


def evaluate_fold(train, test, inputs, results, data=None):
    train_values = np.concatenate([inputs[run["id"]] for run in train])
    center = train_values.mean(axis=0)
    scale = train_values.std(axis=0).clip(min=1e-6)
    grouped = {"Training": [], "Inference": []}
    for run in train:
        grouped[run["truth"]].append((inputs[run["id"]] - center) / scale)

    for method in METHODS:
        models = {label: fit(group, method) for label, group in grouped.items()}
        for run in test:
            run_id = run["id"]
            values = (inputs[run_id] - center) / scale
            points = trajectory(values, models, method)
            first = next((point for point in points if point["decision"] != UNKNOWN), None)
            if data is not None:
                entry = data[run_id]
                entry["predictions"][method] = {"end": points[-1], "first": first}
                if method == "AR(1)":
                    entry["evidence"] = points
            for horizon, rows in results[method].items():
                if horizon == "first":
                    selected = first
                else:
                    selected = next((p for p in reversed(points) if p["n"] <= horizon), None)
                if selected:
                    rows[run_id] = (run["truth"], selected["decision"], selected["n"])
                else:
                    rows[run_id] = (run["truth"], UNKNOWN, 0)


def familiar_scores(runs, vectors, horizons):
    """Reference experiment: hold out the seed, fit on the same family only."""
    binary = [run for run in runs if run["truth"] != "Control"]
    results = {method: {horizon: {} for horizon in horizons} for method in METHODS}
    for family in sorted({run["family"] for run in binary}):
        group = [run for run in binary if run["family"] == family]
        seeds = {run["seed"] for run in group}
        if len(seeds) < 2:
            return None
        for seed in sorted(seeds):
            train = [run for run in group if run["seed"] != seed]
            test = [run for run in group if run["seed"] == seed]
            evaluate_fold(train, test, vectors, results)
    return results


def evaluate(runs, channels, inputs, factor):
    period = runs[0]["interval_ms"] * factor
    count = len(runs[0]["samples"]) // factor
    horizons = [count // 4, count // 2, count, "first"]
    results = {method: {horizon: {} for horizon in horizons} for method in METHODS}
    data = {}
    vectors = {}
    for run in runs:
        entry = signals(run, channels, factor, period)
        entry["predictions"] = {}
        data[run["id"]] = entry
        vectors[run["id"]] = np.array([entry["time"][key] for key in inputs]).T
    for family in sorted({run["family"] for run in runs}):
        train, test = split(runs, family)
        evaluate_fold(train, test, vectors, results, data)
    familiar = familiar_scores(runs, vectors, horizons)
    metrics = {}
    paired_ids = [run["id"] for run in runs if run["task"] in ("training", "batch")]
    for method, by_horizon in results.items():
        metrics[method] = {}
        for key, rows in by_horizon.items():
            stats = summarize(list(rows.values()), period)
            stats["paired"] = summarize([rows[run_id] for run_id in paired_ids], period)
            if familiar:
                reference = familiar[method][key]
                stats["familiar"] = summarize(list(reference.values()), period)
                stats["familiar"]["paired"] = summarize([reference[i] for i in paired_ids], period)
            metrics[method][key] = stats
    return {"interval": period, "count": count, "data": data, "metrics": metrics}


def report(path):
    runs = load(path)
    channels = [key for key in runs[0]["samples"][0] if key != "ms"]
    inputs = [key for key in ("user", "kernel", "power", "gpu", "memory_busy") if key in channels]
    if not inputs:
        raise ValueError("No supported classifier inputs.")
    metadata = []
    for run in runs:
        record = {key: value for key, value in run.items() if key != "samples"}
        record["timestamps"] = [row["ms"] for row in run["samples"]]
        record["max_jitter_ms"] = max(abs(ms - i * run["interval_ms"])
                                      for i, ms in enumerate(record["timestamps"], 1))
        train, _ = split(runs, run["family"])
        record["fit_ids"] = [item["id"] for item in train]
        metadata.append(record)
    return {
        "study": path.name, "channels": channels, "inputs": inputs, "runs": metadata,
        "bound": BOUND, "max_error": MAX_ERROR, "minimum": WINDOW, "unknown": UNKNOWN,
        "levels": [evaluate(runs, channels, inputs, factor) for factor in FACTORS],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", type=Path)
    parser.add_argument("--output", type=Path, help="Save full JSON, including per-prefix evidence")
    args = parser.parse_args()
    study = report(args.study)
    if args.output:
        with args.output.open("x") as destination:
            json.dump(study, destination, allow_nan=False)
    print("Period  Method    Correct   Miss   False alarm   Abstain   Rejected controls")
    for level in study["levels"]:
        for name, metrics in level["metrics"].items():
            end = metrics[level["count"]]
            print(f"{level['interval']:4}ms  {name:9} {end['correct']:5} {end['misses']:7}"
                  f" {end['false_alarms']:10} {end['abstained']:10} {end['rejected']:11}")
