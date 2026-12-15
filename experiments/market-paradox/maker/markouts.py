"""Transaction-level adverse selection. Treat screens as diagnostic, not a fill simulation."""

import json
from collections import Counter, defaultdict
from statistics import fmean

import numpy as np

from bands import estimate
from forecast import block_interval
from maker_models import MODELS, History, features, fit_flow, matrix, ridge
from maker_panel import MARKS, panels, period
from panel import RESULTS
from study import write_csv


def markout(sign, price, reference):
    """Positive means profitable for the liquidity supplier, cents per share."""
    return sign * (price - reference) * 100


def print_data(data, flow, delay):
    rows = []
    design = []
    for panel in data:
        history = History(panel, flow)
        for ms, lag, taker, tick, micro, recent, earlier, marks in panel["prints"]:
            signal = recent if delay == 1 else earlier
            if not signal or not marks[1]:
                continue
            bid, ask = signal[:2]
            mid = (bid + ask) / 20000
            price = tick / 10000
            half = (ask - bid) / 200
            before = ms // 1000 - delay
            item = {
                "market": panel["market"], "day": panel["day"], "asset": panel["symbol"],
                "split": period(panel["day"]), "ms": ms, "side": taker, "price": price,
                "shares": micro / 1000000, "mid": mid, "half": half,
                "capture": markout(taker, price, mid),
                "at_quote": int(tick == (ask if taker == 1 else bid)),
                "settlement": markout(taker, price, panel["outcome"]),
                "fresh30": int(marks[1][1] < 30000),
                "conflict": taker * (signal[3] - mid) * 100,
            }
            for seconds, point in zip(MARKS, marks):
                item[f"pnl{seconds}"] = markout(taker, price, point[0] / 20000) if point else None
            item["adverse"] = item["capture"] - item["pnl30"]
            rows.append(item)
            design.append(features(panel, signal, history, before, -taker))
    return rows, np.array(design)


def split_mask(rows, name):
    return np.array([row["split"] == name for row in rows])


def omission_benchmark(rows, method, field="pnl30"):
    """Random omission conditional on the number retained on each day, in expectation."""
    groups = defaultdict(list)
    for row in rows:
        if row[field] is not None:
            groups[row["day"]].append(row)
    effects = []
    raw = []
    rates = []
    for day, group in sorted(groups.items()):
        rate = fmean(row[f"skip_{method}"] for row in group)
        difference = fmean(-row[f"skip_{method}"] * row[field] for row in group)
        raw.append(difference)
        effects.append(difference + rate * fmean(row[field] for row in group))
        rates.append(rate)
    return {
        "skip": fmean(rates), "versus_all": fmean(raw), "all_ci": block_interval(raw),
        "versus_random": fmean(effects), "ci": block_interval(effects),
    }, effects


def evaluate(rows, design):
    train = split_mask(rows, "train")
    validation = split_mask(rows, "validation")
    target = np.array([row["pnl30"] for row in rows])
    for name, columns in MODELS.items():
        score = ridge(matrix(design, columns), target, train)
        # Freeze one cutoff using validation features. No test-set quota selection.
        cutoff = np.quantile(score[validation], .20)
        for row, value in zip(rows, score):
            row[f"score_{name}"] = float(value)
            row[f"skip_{name}"] = int(value < cutoff)
    test = [row for row in rows if row["split"] == "test"]
    summary = {"coverage": dict(Counter(row["split"] for row in rows))}
    for key in ["capture", "adverse", "pnl5", "pnl30", "pnl60", "settlement", "fresh30", "at_quote"]:
        summary[key] = estimate(test, key, "day")
    summary["models"] = {}
    own = None
    for name in MODELS:
        score, effects = omission_benchmark(test, name)
        if name == "own":
            own = effects
        contrast = [effect - baseline for effect, baseline in zip(effects, own)]
        score["increment"] = fmean(contrast)
        score["increment_ci"] = block_interval(contrast)
        for row in test:
            row[f"sq_{name}"] = (row[f"score_{name}"] - row["pnl30"]) ** 2
        score["mse"] = estimate(test, f"sq_{name}", "day")["mean"]
        summary["models"][name] = score
    summary["sensitivity"] = {}
    for label, group in {
        "touch": [row for row in test if row["at_quote"]],
        "refreshed": [row for row in test if row["fresh30"]],
        "not_extreme": [row for row in test if .05 <= row["mid"] <= .95],
        "aligned": [row for row in test if row["conflict"] >= 2],
        "against": [row for row in test if row["conflict"] <= -2],
    }.items():
        if group:
            summary["sensitivity"][label] = {
                "pnl": estimate(group, "pnl30", "day"),
                "full": omission_benchmark(group, "full")[0],
            }
    summary["horizons"] = {field: omission_benchmark(test, "full", field)[0]
                           for field in ("pnl5", "pnl60", "settlement")}
    return summary, test


def run():
    data = list(panels())
    flow = fit_flow(data)
    print("Hawkes:", flow)
    result = {"flow": flow}
    for delay in (1, 5):
        rows, design = print_data(data, flow, delay)
        report, test = evaluate(rows, design)
        result[str(delay)] = report
        write_csv(f"markouts_{delay}.csv", test)
        print("Lead", delay, report["coverage"], "gross", report["pnl30"])
        for name, model in report["models"].items():
            print(name, "vs random", round(model["versus_random"], 4),
                  "increment", round(model["increment"], 4),
                  [round(value, 4) for value in model["increment_ci"]])
    (RESULTS / "markouts.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    run()
