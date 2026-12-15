"""Separate activity, markout and queue selection on the same clock opportunities."""

import json
from collections import defaultdict
from statistics import fmean

from catalog import read_json
from control import qualifies
from forecast import block_interval
from maker_panel import panels, period
from panel import RESULTS
from study import write_csv


def paired_means(records, field):
    daily = defaultdict(list)
    for item in records:
        daily[item["day"]].append(item[field])
    values = [fmean(group) for day, group in sorted(daily.items())]
    if not values:
        return {"n": 0}
    return {"n": len(records), "days": len(values), "mean": fmean(values),
            "ci": block_interval(values)}


def balanced_effect(records, scenario):
    # Match within a day by random thinning of the known-queue front sample.
    groups = defaultdict(list)
    for row in records:
        groups[row["day"]].append(row)
    differences = []
    for day, rows in sorted(groups.items()):
        retained = [row["mark"] for row in rows if row[scenario]]
        if retained:
            differences.append(fmean(retained) - fmean(row["mark"] for row in rows))
    if not differences:
        return None
    return {"days": len(differences), "mean": fmean(differences), "ci": block_interval(differences)}


def clock_sample():
    predictions = read_json(RESULTS / "clock_scores.json.gz")
    standard = predictions["standard"]
    output = []
    offset = 0
    for panel in panels():
        if period(panel["day"]) != "test":
            continue
        for sec, signal, future, sides in panel["clock"]:
            for index, direction in enumerate((1, -1)):
                row = sides[index]
                offset += 1
                if row["cause"] != "touch" or future is None:
                    continue
                price = signal[index] / 10000
                mark = 100 * direction * (future[0] / 20000 - price)
                record = {
                    "day": panel["day"], "asset": panel["symbol"], "market": panel["market"],
                    "sec": sec, "maker_sign": direction, "price": price, "ahead": row["ahead"],
                    "mark": mark, "terminal": direction * (panel["outcome"] - price) * 100,
                    "ambiguous": row["ambiguous"],
                    "aligned": int(direction * (signal[3] - (signal[0] + signal[1]) / 20000) < 0),
                    "estimated_touch": standard["signed"][offset - 1],
                }
                for label in ("front", "strict", "known_front", "half_queue", "back_queue", "back_strict"):
                    record[label] = int(qualifies(row, label))
                output.append(record)
    if offset != len(standard["signed"]):
        raise ValueError("Unpaired clocks")
    return output


def run():
    rows = clock_sample()
    write_csv("maker_touches.csv", rows)
    known = [row for row in rows if row["known_front"]]
    result = {}
    cuts = {"all": rows, "against_maker": [row for row in rows if row["aligned"]],
            "other": [row for row in rows if not row["aligned"]]}
    for label in ("front", "strict", "known_front", "half_queue", "back_queue", "back_strict"):
        cuts[label] = [row for row in rows if row[label]]
    for label, selected in cuts.items():
        result[label] = {"mark": paired_means(selected, "mark"),
                         "terminal": paired_means(selected, "terminal")}
        print(label, result[label]["mark"])
    for label in ("half_queue", "back_queue"):
        result[label]["vs_random"] = balanced_effect(known, label)
        print(label, "vs random", result[label]["vs_random"])
    (RESULTS / "selection.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    run()
