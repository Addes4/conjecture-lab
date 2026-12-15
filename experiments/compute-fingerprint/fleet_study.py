"""Holdout checks for synchronous four-board counter measurements."""

import gzip
import json

import numpy as np

from experiment import OUTPUT, counts, summaries, votes, write_result
from fleet import MODES, plan
from transfer import FOLDS, folds


def load_fleet():
    runs = []
    for sku in ("L4", "H100"):
        with gzip.open(OUTPUT / f"fleet-{sku}.json.gz") as stream:
            block = json.load(stream)
        sequence = [(run["seed"], run["family"], run["batch"], run["mode"], run["slot"]) for run in block]
        if sequence != plan(sku):
            raise ValueError(f"Unmatched conditions for {sku}")
        for run in block:
            if run["hardware"]["count"] != 4 or run["interval_ms"] != 100 or len(run["samples"]) != 50:
                raise ValueError("Wrong sensor configuration")
            if run["sku"] != sku or run["hardware"] != block[0]["hardware"]:
                raise ValueError("Unexpected device switch")
        runs.extend(block)
    return runs


def describe(runs):
    rows = [sample for run in runs for sample in run["samples"]]
    elapsed = np.array([row["ms"] for row in rows]).reshape(-1, 50)
    errors = abs(elapsed - 100 * np.arange(1, 51))
    if np.any(np.diff(elapsed, axis=1) <= 0) or errors.max() >= 100:
        raise ValueError("Missed four-device polling deadline")
    return {
        "runs": len(runs), "samples": len(rows),
        "gpu": {run["sku"]: run["hardware"]["gpu"] for run in runs},
        "jitter_ms": np.percentile(errors, [50, 99, 100]).tolist(),
        "query_ms": np.percentile([row["query_ms"] for row in rows], [50, 99, 100]).tolist(),
    }


def enroll(rows, features):
    centered = features.copy()
    for index in range(len(features)):
        reference = (rows["mode"] == "inference") & (rows["seed"] != rows["seed"][index])
        for field in ("family", "batch", "sku"):
            reference &= rows[field] == rows[field][index]
        if reference.sum() != 2:
            raise ValueError("Expected two separate inference runs")
        centered[index] -= np.median(features[reference], axis=0)
    return centered


def paired_signals(runs):
    """Post-plan matched contrasts. No classifier or window independence assumption."""
    result = {}
    for field in ("watts", "busy", "memory", "spread"):
        blocks = {}
        for run in runs:
            key = (run["sku"], run["family"], run["seed"], run["batch"])
            value = np.median([point[field] for point in run["samples"]])
            blocks.setdefault(key, {})[run["mode"]] = value
        result[field] = {}
        for label, baseline in (("one", "inference"), ("different_batch", "inference"),
                                ("all", "inference"), ("one", "different_batch")):
            differences = np.array([item[label] - item[baseline] for item in blocks.values()])
            result[field][f"{label}-{baseline}"] = {
                "above": int((differences > 0).sum()), "tied": int((differences == 0).sum()),
                "below": int((differences < 0).sum()), "median": float(np.median(differences)),
            }
    return result


def evaluate(rows, inputs, mode, robust):
    task = rows["mode"]
    truth = (task == "one").astype(int)
    primary = np.isin(task, ["one", "inference"])
    fit = primary.copy()
    if robust:
        fit |= task == "different_batch"
    scores = np.full(len(task), np.nan)
    for train, test in folds(rows, mode):
        scores[test] = votes(inputs, truth, train & fit, test)
    if not np.isfinite(scores).all():
        raise ValueError("Incomplete fold")
    decision = scores >= 0.5
    result = counts(truth[primary], decision[primary])
    result["flagged"] = {name: int(decision[task == name].sum()) for name in MODES}
    result["by_device"] = {}
    for name in np.unique(rows["sku"]):
        on_device = rows["sku"] == name
        result["by_device"][name] = {key: int(decision[on_device & (task == key)].sum()) for key in MODES}
    result["votes"] = scores.round(6).tolist()
    return result


def paper_table(quality, results):
    rows = [
        r"\begin{center}",
        r"\begin{tabular*}{\linewidth}{@{\extracolsep{\fill}}llrrrr@{}}",
        r"\toprule",
        r"Field & Fit & One trains & Uniform & Different batch & All train\\",
        r"\midrule",
    ]
    for field in ("clock", "spread"):
        for fit in ("standard", "diverse"):
            row = results[f"{field}-blind-{fit}"]["device"]["flagged"]
            entries = [field.title(), fit.title(), row["one"], row["inference"],
                       row["different_batch"], row["all"]]
            rows.append(" & ".join(map(str, entries)) + r"\\")
    rows.extend([r"\bottomrule", r"\end{tabular*}", r"\end{center}"])
    devices = " and ".join(quality["gpu"].values())
    rows.append(f"Devices: {devices}. Across {quality['samples']:,} polls, "
                f"the 99th percentile query time was {quality['query_ms'][1]:.2f} ms.")
    (OUTPUT / "fleet-results.tex").write_text("\n".join(rows) + "\n")


def main():
    runs = load_fleet()
    quality = describe(runs)
    print("Quality", quality)
    paired = paired_signals(runs)
    print("Paired activity spread", paired["spread"])
    rows = {key: np.array([run[key] for run in runs]) for key in ("family", "batch", "seed", "mode", "sku")}
    results = {}
    for fourth in ("clock", "spread"):
        channels = ["watts", "busy", "memory", fourth]
        data = np.array([[[point[name] for name in channels] for point in run["samples"]] for run in runs])
        if not np.isfinite(data).all():
            raise ValueError("Non-finite telemetry")
        features = summaries(data)
        for reference in ("blind", "enrolled"):
            inputs = features if reference == "blind" else enroll(rows, features)
            for training in ("standard", "diverse"):
                key = f"{fourth}-{reference}-{training}"
                results[key] = {}
                for split in FOLDS:
                    if reference == "enrolled" and split == "seed":
                        continue
                    result = evaluate(rows, inputs, split, training == "diverse")
                    results[key][split] = result
                    print(key, split, result["balanced"], result["flagged"])
    views = []
    for run in runs:
        view = {key: run[key] for key in ("id", "family", "batch", "seed", "mode", "sku")}
        for name in ("watts", "busy", "memory", "clock", "spread"):
            view[name] = [point[name] for point in run["samples"]]
        views.append(view)
    write_result("fleet.json", {"quality": quality, "results": results, "paired": paired, "runs": views})
    paper_table(quality, results)


if __name__ == "__main__":
    main()
