"""A two-counter, training-free test for leaving the permitted inference line."""

import numpy as np
from sklearn.metrics import roc_auc_score

from experiment import write_result
from fleet_study import load_fleet


def activity(run):
    return np.array([np.mean([sample[name] for sample in run["samples"]])
                     for name in ("busy", "memory")])


def project(point, low, high):
    tangent = high - low
    length = np.linalg.norm(tangent)
    if length < 1e-6:
        raise ValueError("Coincident reference endpoints")
    normal = np.array([-tangent[1], tangent[0]]) / length
    signed = (point - low) @ normal
    fraction = (point - low) @ tangent / length**2
    projection = low + fraction * tangent
    nearest = min(np.linalg.norm(point - low), np.linalg.norm(point - high))
    return {"distance": float(abs(signed)), "nearest": float(nearest),
            "signed": float(signed), "fraction": float(fraction), "projected": projection.tolist()}


def coordinates(runs):
    output = []
    for run in runs:
        references = [other for other in runs if other["family"] == run["family"]
                      and other["sku"] == run["sku"] and other["seed"] != run["seed"]
                      and other["mode"] == "inference"]
        endpoints = []
        for batch in (16, 128):
            members = [activity(other) for other in references if other["batch"] == batch]
            if len(members) != 2:
                raise ValueError("Two other seeds required per endpoint")
            endpoints.append(np.mean(members, axis=0))
        point = activity(run)
        row = {key: run[key] for key in ("id", "sku", "family", "seed", "batch", "mode")}
        row.update(project(point, *endpoints))
        row.update(point=point.tolist(), low=endpoints[0].tolist(), high=endpoints[1].tolist())
        output.append(row)
    return output


def evaluate(rows, metric):
    # The reference readings for each test row come from its own hardware/family.
    # No labels of training runs enter the threshold or the permitted direction.
    decisions = []
    for test in rows:
        calibration = [row[metric] for row in rows if row["sku"] != test["sku"]
                       and row["family"] != test["family"]
                       and row["mode"] in ("inference", "different_batch")]
        if len(calibration) != 36:
            raise ValueError("Incomplete permitted reference data")
        rank = (1 + np.sum(np.asarray(calibration) >= test[metric])) / 37
        decisions.append(rank <= 0.05)
        test[metric + "_rank"] = float(rank)
    return metrics(rows, metric, np.array(decisions))


def metrics(rows, metric, flags):
    modes = np.array([row["mode"] for row in rows])
    scores = np.array([row[metric] for row in rows])
    permitted = np.isin(modes, ["inference", "different_batch"])
    training = modes == "one"
    select = permitted | training
    result = {"auc": float(roc_auc_score(training[select], scores[select])), "by_mode": {}}
    for mode in np.unique(modes):
        mask = modes == mode
        result["by_mode"][mode] = {
            "total": int(mask.sum()), "flagged": int(flags[mask].sum()),
            "median": float(np.median(scores[mask])),
        }
    return result


if __name__ == "__main__":
    records = coordinates(load_fleet())
    result = {"rows": records}
    for key in ("distance", "nearest", "signed"):
        result[key] = evaluate(records, key)
        print(key, result[key])
    write_result("geometry.json", result)
