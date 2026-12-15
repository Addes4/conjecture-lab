"""Audit signed print returns, compare share and transaction weights, diagnose selection."""

import csv
import json
from collections import defaultdict
from statistics import fmean

from forecast import block_interval
from maker_panel import panels
from panel import RESULTS
from study import write_csv


def read(name):
    with (RESULTS / name).open() as stream:
        return list(csv.DictReader(stream))


def summary(daily):
    return {"days": len(daily), "mean": fmean(daily), "ci": block_interval(daily)}


def check_assignment():
    checked = 0
    for panel in panels():
        if panel["day"] < "2026-11-14":
            continue
        for ms, lag, taker, tick, micro, signal, earlier, marks in panel["prints"]:
            if not marks[1]:
                continue
            decision = ms // 1000 - 1
            if not 1000 <= ms - decision * 1000 < 2000:
                raise ValueError("Decision too late")
            checked += 1
    return checked


def weighted(group, name, cap=None):
    weights = [row["shares"] for row in group]
    if cap:
        weights = [min(value, cap) for value in weights]
    return sum(row[name] * weight for row, weight in zip(group, weights)) / sum(weights)


def audit():
    rows = read("markouts_1.csv")
    if len(rows) != check_assignment():
        raise ValueError("Cohort mismatch")
    groups = defaultdict(list)
    for item in rows:
        row = {name: float(item[name]) for name in ("side", "price", "mid", "capture",
               "shares", "pnl30", "adverse", "skip_full", "skip_own", "settlement")}
        if abs(row["capture"] - row["adverse"] - row["pnl30"]) > 1e-9:
            raise ArithmeticError("Invalid spread attribution")
        if abs(100 * row["side"] * (row["price"] - row["mid"]) - row["capture"]) > 1e-9:
            raise ArithmeticError("Wrong side")
        row["saved"] = -row["pnl30"] * row["skip_full"]
        row["direct"] = row["pnl30"] * (row["skip_own"] - row["skip_full"])
        row["increment"] = row["pnl30"] * (row["skip_own"] - row["skip_full"])
        groups[item["day"]].append(row)
    daily = []
    for day, group in sorted(groups.items()):
        marks = [row["pnl30"] for row in group]
        mean = fmean(marks)
        share_mean = weighted(group, "pnl30")
        # Weighted - equal = within-date size/markout covariance / mean size.
        average_size = fmean(row["shares"] for row in group)
        covariance = fmean((row["shares"] - average_size) * (row["pnl30"] - mean) for row in group)
        if abs(share_mean - mean - covariance / average_size) > 1e-8:
            raise ArithmeticError("Size attribution failed")
        daily.append({
            "day": day, "n": len(group), "print": mean, "share": share_mean,
            "size_effect": share_mean - mean, "vol_capture": weighted(group, "capture"),
            "vol_adverse": weighted(group, "adverse"), "vol_settlement": weighted(group, "settlement"),
            "cap100": weighted(group, "pnl30", 100), "cap500": weighted(group, "pnl30", 500),
            "vol_saved": weighted(group, "saved"), "vol_full_vs_own": weighted(group, "increment"),
            "print_saved": fmean(row["saved"] for row in group),
            "full_minus_own": fmean(row["direct"] for row in group),
        })
    scores = {key: summary([row[key] for row in daily]) for key in daily[0] if key not in ("n", "day")}
    report = json.loads((RESULTS / "markouts.json").read_text())["1"]
    if abs(scores["print"]["mean"] - report["pnl30"]["mean"]) > 1e-8:
        raise ArithmeticError("Inconsistent aggregate")
    write_csv("maker_daily.csv", daily)
    (RESULTS / "maker_weights.json").write_text(json.dumps(scores, indent=2) + "\n")
    print("Verified", len(rows), "test prints on", len(daily), "dates")
    for key, result in scores.items():
        print(key, round(result["mean"], 4), [round(x, 4) for x in result["ci"]])


if __name__ == "__main__":
    audit()
