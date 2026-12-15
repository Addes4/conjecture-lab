"""Read-only reconstruction of the study's main numbers, without importing its models."""

import csv
import gzip
import hashlib
import json
import math
from collections import Counter, defaultdict
from pathlib import Path
from statistics import fmean


BASE = Path(__file__).resolve().parent / "results"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def equal(observed, reference, tolerance=1e-8):
    require(abs(observed - float(reference)) <= tolerance, f"{observed} != {reference}")


def read_table(name):
    with (BASE / name).open() as stream:
        return list(csv.DictReader(stream))


def read_json(name):
    return json.loads((BASE / name).read_text())


def load_panels():
    days = read_table("maker_coverage.csv")
    require(len(days) == 60 and len({row["day"] for row in days}) == 60, "Day cohort")
    panels = []
    for row in days:
        payload = gzip.decompress((BASE / "maker" / (row["day"] + ".json.gz")).read_bytes())
        require(hashlib.sha256(payload).hexdigest() == row["sha256"], "Payload checksum")
        data = json.loads(payload)
        require(all(item["day"] == row["day"] for item in data), "Inconsistent dates")
        require(sum(len(item["prints"]) for item in data) == int(row["print_features"]), "Print coverage")
        if row["day"] >= "2026-11-14":
            panels.extend(data)
    sign_checks = read_table("maker_sides.csv")
    require(all(row["sign_agrees"] == "1" for row in sign_checks), "Transaction-side mismatch")
    print(f"Verified {len(days)} payloads and {len(sign_checks)} reported sign matches.")
    return panels


def daily(groups):
    return fmean(fmean(values) for values in groups.values())


def check_prints(panels):
    labels = read_table("markouts_1.csv")
    report = read_json("markouts.json")["1"]
    observed = defaultdict(list)
    captures = defaultdict(list)
    withheld = defaultdict(list)
    own_omitted = defaultdict(list)
    offset = 0
    for panel in panels:
        for ms, lag, sign, tick, size, before, earlier, marks in panel["prints"]:
            if not marks[1]:
                continue
            row = labels[offset]
            offset += 1
            day = panel["day"]
            require(day == row["day"] and row["market"] == panel["market"], "Forecast alignment")
            require(int(row["ms"]) == ms and int(row["side"]) == sign, "Transaction alignment")
            price = tick / 10000
            midpoint = (before[0] + before[1]) / 20000
            future = marks[1][0] / 20000
            spread = sign * (price - midpoint) * 100
            gross = sign * (price - future) * 100
            equal(spread, row["capture"])
            equal(gross, row["pnl30"])
            equal(spread - gross, row["adverse"])
            observed[day].append(gross)
            captures[day].append(spread)
            withheld[day].append(int(row["skip_full"]))
            own_omitted[day].append(int(row["skip_own"]))
    require(offset == len(labels), "Unexpected test rows")
    equal(daily(observed), report["pnl30"]["mean"])
    equal(daily(captures), report["capture"]["mean"])
    random = {}
    results = {}
    for name, masks in [("full", withheld), ("own", own_omitted)]:
        gains = []
        relative = []
        for day, values in observed.items():
            gain = -fmean(flag * mark for flag, mark in zip(masks[day], values))
            gains.append(gain)
            relative.append(gain + fmean(masks[day]) * fmean(values))
        equal(fmean(gains), report["models"][name]["versus_all"])
        results[name] = gains
        random[name] = fmean(relative)
        equal(random[name], report["models"][name]["versus_random"])
    increment = random["full"] - random["own"]
    equal(increment, report["models"]["full"]["increment"])
    direct = fmean(results["full"]) - fmean(results["own"])
    print(f"{offset:,} test prints; capture {daily(captures):.4f}c; 30s gross {daily(observed):.4f}c; "
          f"direct {direct:+.4f}c; random-adjusted {increment:+.4f}c.")


def clock_observations(panels, strict):
    for panel in panels:
        for sec, signal, future, sides in panel["clock"]:
            pair = []
            for item in sides:
                hit = bool(item["prints"])
                require(hit == (item["cause"] == "touch"), "Inconsistent touch")
                require(all(0 < trade[0] <= item["end"] * 1000 for trade in item["prints"]), "Late print")
                if hit:
                    require(item["prints"][0][3] == item["ambiguous"], "Inconsistent tie")
                if strict and item["ambiguous"]:
                    hit = False
                pair.append(None if item["cause"] == "lost" else int(hit))
            yield panel["day"], pair


def check_risk(panels):
    scores = json.loads(gzip.decompress((BASE / "clock_scores.json.gz").read_bytes()))
    report = read_json("maker_survival.json")
    for label in ("standard", "strict"):
        strict = label == "strict"
        estimates = scores[label]
        metrics = report["strict" if strict else "models"]
        side_metrics = report["side_strict" if strict else "side"]
        losses = {name: defaultdict(list) for name in estimates}
        accuracy = {name: defaultdict(list) for name in ("signed", "unsigned")}
        offset = 0
        counts = Counter()
        for day, pair in clock_observations(panels, strict):
            for position, outcome in enumerate(pair):
                counts[outcome] += 1
                if outcome is None:
                    continue
                for name, predictions in estimates.items():
                    probability = predictions[offset + position]
                    cost = -math.log(max(1e-10, probability if outcome else 1 - probability))
                    losses[name][day].append(cost)
            if None not in pair and sum(pair) == 1:
                for name, values in accuracy.items():
                    bid, ask = estimates[name][offset:offset + 2]
                    values[day].append(int((bid > ask) == bool(pair[0])))
            offset += 2
        for name, by_day in losses.items():
            equal(daily(by_day), metrics[name]["log_loss"], 1e-7)
            require(offset == len(estimates[name]), "Forecast count")
        for name, by_day in accuracy.items():
            equal(daily(by_day), side_metrics["means"][name + "_hit"])
        print(f"{label}: {counts[1]} of {offset-counts[None]:,} events; "
              f"flow+queue {daily(losses['flow_queue']):.6f}, full+queue {daily(losses['full_queue']):.6f}; "
              f"one-side accuracy {daily(accuracy['unsigned']):.2%} -> {daily(accuracy['signed']):.2%}.")


def check_queue(panels):
    counts = Counter()
    for panel in panels:
        for sec, signal, mark, sides in panel["clock"]:
            for side in sides:
                amount = sum(trade[2] for trade in side["prints"])
                if amount >= 10000000 and mark:
                    counts["front"] += 1
                    if side["ahead"] is not None:
                        ahead = round(side["ahead"] * 1000000)
                        counts["known_front"] += 1
                        counts["half_queue"] += int(amount * 2 >= ahead + 20000000)
                        counts["back_queue"] += int(amount >= ahead + 10000000)
    expected = read_json("selection.json")
    for scenario, count in counts.items():
        equal(count, expected[scenario]["mark"]["n"])
    control = read_json("control.json")
    results = read_table("control_daily.csv")
    for name, policies in control.items():
        if name == "training":
            continue
        for policy, stats in policies.items():
            subset = [row for row in results if row["scenario"] == name and row["policy"] == policy]
            for key in ("fills", "posted", "settlement", "marked", "inventory_sq"):
                equal(sum(float(row[key]) for row in subset), stats[key])
    print("No-inventory 10-share eligibility:", dict(counts), "; all policy totals reconciled.")


if __name__ == "__main__":
    panels = load_panels()
    check_prints(panels)
    check_risk(panels)
    check_queue(panels)
