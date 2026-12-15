"""Competing risks for a posted quote: opposing activity versus observable replacement."""

import json
from collections import Counter, defaultdict
from statistics import fmean

import numpy as np

from catalog import save_json
from forecast import block_interval
from maker_models import History, MODELS, features, incidence, matrix, rate_fit, ridge
from maker_panel import panels, period
from markouts import print_data, split_mask
from panel import RESULTS


def clock_rows(data, flow):
    rows = []
    values = []
    for panel in data:
        history = History(panel, flow)
        for sec, signal, mark, sides in panel["clock"]:
            for side, scenario in zip((1, -1), sides):
                rows.append({
                    "market": panel["market"], "day": panel["day"], "sec": sec,
                    "side": side, "symbol": panel["symbol"], "split": period(panel["day"]),
                    "time": scenario["time"], "cause": scenario["cause"],
                    "ambiguous": scenario["ambiguous"],
                    "queue": scenario["ahead"],
                })
                values.append(features(panel, signal, history, sec, side))
    return rows, np.array(values)


def rates(rows, values, strict=False):
    duration = np.array([row["time"] for row in rows], float)
    train = split_mask(rows, "train")
    test = split_mask(rows, "test")
    touch = np.array([row["cause"] == "touch" and not (strict and row["ambiguous"]) for row in rows])
    replace = np.array([row["cause"] == "replace" or bool(strict and row["ambiguous"]) for row in rows])
    result = {}
    for name, columns in MODELS.items():
        design = matrix(values, columns)
        hit_rate = rate_fit(design, train, duration, touch)
        cancel_rate = rate_fit(design, train, duration, replace)
        result[name] = incidence(hit_rate[test], cancel_rate[test], 10)
    queue = np.array([[row["queue"] is None, np.log1p(row["queue"] or 0)] for row in rows])
    for name in ("flow", "full"):
        design = np.column_stack((matrix(values, MODELS[name]), queue))
        hit_rate = rate_fit(design, train, duration, touch)
        cancel_rate = rate_fit(design, train, duration, replace)
        result[name + "_queue"] = incidence(hit_rate[test], cancel_rate[test], 10)
    # Hold cross-market activity and disagreement magnitude fixed while adding
    # direction. Otherwise a liquid comparison market can be mistaken for alpha.
    activity = matrix(values, ["proxy_width", "proxy_age", "filter_uncertainty"])
    signed = matrix(values, ["gap", "outside", "filtered_gap"])
    common = np.column_stack((matrix(values, MODELS["flow"]), queue, activity, np.abs(signed)))
    for name, design in [("unsigned", common), ("signed", np.column_stack((common, signed)))]:
        hit_rate = rate_fit(design, train, duration, touch)
        cancel_rate = rate_fit(design, train, duration, replace)
        result[name] = incidence(hit_rate[test], cancel_rate[test], 10)
    constant = np.mean(touch[train])
    result["constant"] = np.full(test.sum(), constant)
    return result


def score_rates(actual, probabilities, strict=False):
    outcome = np.array([row["cause"] == "touch" and not (strict and row["ambiguous"])
                        for row in actual], float)
    valid = np.array([row["cause"] != "lost" for row in actual])
    times = defaultdict(list)
    for i, row in enumerate(actual):
        if valid[i]:
            times[row["day"]].append(i)
    result = {}
    for name, estimates in probabilities.items():
        predicted = np.clip(estimates, 1e-10, 1 - 1e-10)
        logloss = -outcome * np.log(predicted) - (1 - outcome) * np.log1p(-predicted)
        error = (outcome - predicted) ** 2
        top = valid & (predicted >= np.quantile(predicted[valid], .90))
        daily = [float(np.mean(logloss[ids])) for ids in times.values()]
        result[name] = {
            "daily": daily, "log_loss": fmean(daily),
            "brier": float(np.mean(error[valid])), "predicted": float(np.mean(predicted[valid])),
            "actual": float(np.mean(outcome[valid])), "top_share": float(np.mean(top[valid])),
            "top_rate": float(np.mean(outcome[top])), "captured": int(outcome[top].sum()),
        }
    reference = result["own"]["daily"]
    for challenger, baseline in [("full", "flow"), ("full_queue", "flow_queue")]:
        difference = [value - ref for value, ref in zip(result[challenger]["daily"], result[baseline]["daily"])]
        result[challenger]["vs_flow"] = fmean(difference)
        result[challenger]["vs_flow_ci"] = block_interval(difference)
    signed_delta = [a - b for a, b in zip(result["signed"]["daily"], result["unsigned"]["daily"])]
    result["signed"]["vs_unsigned"] = fmean(signed_delta)
    result["signed"]["vs_unsigned_ci"] = block_interval(signed_delta)
    for entry in result.values():
        difference = [value - ref for value, ref in zip(entry.pop("daily"), reference)]
        entry["delta"] = fmean(difference)
        entry["ci"] = block_interval(difference)
    return result


def side_test(actual, probabilities, strict=False):
    # Conditional on exactly one touch. Compare odds, since either side can hit.
    by_day = defaultdict(list)
    for i in range(0, len(actual), 2):
        pair = actual[i:i+2]
        if any(row["cause"] == "lost" for row in pair):
            continue
        touched = [row["cause"] == "touch" and not (strict and row["ambiguous"]) for row in pair]
        if sum(touched) != 1:
            continue
        metrics = {}
        for name in ("flow_queue", "unsigned", "signed"):
            bid, ask = np.clip(probabilities[name][i:i+2], 1e-12, 1 - 1e-12)
            prob = bid * (1 - ask) / (bid * (1 - ask) + ask * (1 - bid))
            metrics[name] = float(-np.log(prob if touched[0] else 1 - prob))
            metrics[name + "_hit"] = int((prob > .5) == touched[0])
        by_day[pair[0]["day"]].append(metrics)
    averages = []
    for day, observations in sorted(by_day.items()):
        averages.append({name: fmean(row[name] for row in observations) for name in observations[0]})
    delta = [row["signed"] - row["unsigned"] for row in averages]
    return {"n": sum(map(len, by_day.values())), "days": len(averages),
            "means": {name: fmean(row[name] for row in averages) for name in averages[0]},
            "delta": fmean(delta), "ci": block_interval(delta)}


def mark_predictions(data, flow, clock_values):
    # Learn the move against a hypothetical order resting at the earlier touch.
    prints, design = print_data(data, flow, 1)
    mask = split_mask(prints, "train")
    target = np.array([row["half"] - row["adverse"] for row in prints])
    result = {}
    for name in ("own", "full"):
        full = np.vstack([matrix(design, MODELS[name]), matrix(clock_values, MODELS[name])])
        fit_mask = np.concatenate([mask, np.zeros(len(clock_values), dtype=bool)])
        outcomes = np.concatenate([target, np.zeros(len(clock_values))])
        result[name] = ridge(full, outcomes, fit_mask)[len(prints):]
    return result


def run():
    flow = json.loads((RESULTS / "markouts.json").read_text())["flow"]
    data = list(panels())
    rows, design = clock_rows(data, flow)
    test = split_mask(rows, "test")
    probabilities = rates(rows, design)
    actual = [row for row in rows if row["split"] == "test"]
    metrics = score_rates(actual, probabilities)
    counts = dict(Counter(row["cause"] for row in actual))
    counts["same_second"] = sum(row["ambiguous"] for row in actual)
    print(counts)
    print("Ten-second touch probability, log loss and top decile rate:")
    for name, value in metrics.items():
        print(name, *(round(value[key], 6) for key in ("actual", "log_loss", "top_rate")),
              "delta vs own", [round(x, 7) for x in value["ci"]])
    strict_prob = rates(rows, design, strict=True)
    strict = score_rates(actual, strict_prob, strict=True)
    output = {"counts": counts, "models": metrics, "strict": strict,
              "side": side_test(actual, probabilities),
              "side_strict": side_test(actual, strict_prob, strict=True)}
    print("Conditional direction:", output["side"], output["side_strict"])
    print("Signed vs magnitude-only:", metrics["signed"]["vs_unsigned"], metrics["signed"]["vs_unsigned_ci"])
    print("Increment over flow with queue:", metrics["full_queue"]["vs_flow"], metrics["full_queue"]["vs_flow_ci"])
    print("Same-second failures treated as replacement:", strict["full_queue"]["vs_flow"], strict["full_queue"]["vs_flow_ci"])
    (RESULTS / "maker_survival.json").write_text(json.dumps(output, indent=2) + "\n")
    conditional = mark_predictions(data, flow, design[test])
    forecasts = []
    for i, row in enumerate(actual):
        record = [row["day"], row["market"], row["sec"], row["side"]]
        for name in ("own", "full"):
            record.extend([round(float(probabilities[name][i]), 9), round(float(conditional[name][i]), 7)])
        forecasts.append(record)
    save_json(RESULTS / "maker_predictions.json.gz", forecasts)
    # Save only the scores necessary for an independent, non-fitting audit.
    scores = {}
    for label, estimates in [("standard", probabilities), ("strict", strict_prob)]:
        scores[label] = {key: values.round(12).tolist() for key, values in estimates.items()
                         if key in ("own", "full", "flow_queue", "full_queue", "unsigned", "signed")}
    save_json(RESULTS / "clock_scores.json.gz", scores)


if __name__ == "__main__":
    run()
