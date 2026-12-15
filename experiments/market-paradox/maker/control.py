"""Exploratory finite-horizon quote control under explicit queue scenarios."""

import json
from collections import Counter, defaultdict
from statistics import fmean

from catalog import read_json
from forecast import block_interval
from maker_panel import END, START, panels, period
from panel import RESULTS
from study import write_csv


LOT = 10
LIMIT = 2
RISK = .05
TERMINAL = .50
ACTIONS = ((0, 0), (1, 0), (0, 1), (1, 1))
SCENARIOS = {
    "front": (0, 0, False, False),
    "front_1s": (0, 1000, False, False),
    "strict": (0, 1000, True, False),
    "known_front": (0, 0, False, True),
    "half_queue": (.5, 0, False, True),
    "back_queue": (1, 0, False, True),
    "back_strict": (1, 1000, True, True),
}


def qualifies(observation, scenario):
    fraction, delay, strict, require_size = SCENARIOS[scenario]
    size = observation["ahead"]
    if require_size and size is None:
        return False
    volume = 0
    for elapsed, price, micro, tie in observation["prints"]:
        if elapsed <= delay:
            # A quote touched before activation cannot be assumed still available.
            return False
        if strict and tie:
            continue
        volume += micro
    # The recorded queue is in shares but print quantities are in microshares.
    return volume / 1000000 >= LOT + fraction * (size or 0)


def choose(inventory, bid, ask, continuation):
    """Expected marked reward plus continuation. Independent side fills are a model assumption."""
    best_action = (0, 0)
    best_value = float("-inf")
    for left, right in ACTIONS:
        if inventory + left > LIMIT or inventory - right < -LIMIT:
            continue
        buy = bid[0] * left
        sell = ask[0] * right
        up = buy * (1 - sell)
        down = sell * (1 - buy)
        value = buy * bid[1] + sell * ask[1]
        value += (1 - up - down) * continuation[inventory]
        if up:
            value += up * continuation[inventory + 1]
        if down:
            value += down * continuation[inventory - 1]
        if value > best_value:
            best_value = value
            best_action = (left, right)
    return best_action, best_value


def continuation(training):
    # Future opportunities are replaced by the training mean. The current
    # action uses the actual causal prediction, not subsequent test quotes.
    rates = []
    for position, sign in [(0, 1), (1, -1)]:
        rewards = []
        opportunities = 0
        for panel in training:
            for sec, signal, point, sides in panel["clock"]:
                opportunities += 1
                if point and sides[position]["cause"] == "touch":
                    rewards.append(sign * (point[0] / 2 - signal[position]) / 100)
        rates.append((len(rewards) / opportunities, fmean(rewards)))
    table = [{q: -TERMINAL * q ** 2 for q in range(-LIMIT, LIMIT + 1)}]
    for _ in range(START, END, 15):
        last = table[-1]
        value = {}
        for inventory in last:
            _, score = choose(inventory, rates[0], rates[1], last)
            value[inventory] = score - RISK * inventory ** 2
        table.append(value)
    return table, rates


def action(name, inventory, forecasts, continuation):
    if name == "always":
        return int(inventory < LIMIT), int(inventory > -LIMIT)
    if name == "positive":
        return (int(inventory < LIMIT and forecasts[0][1][1] > 0),
                int(inventory > -LIMIT and forecasts[1][1][1] > 0))
    if name == "own_control":
        forecasts = [side[0] for side in forecasts]
    else:
        forecasts = [side[1] for side in forecasts]
    return choose(inventory, forecasts[0], forecasts[1], continuation)[0]


def simulate(panel, probabilities, table, policy, scenario):
    inventory = 0
    filled = 0
    gross = 0
    marked = 0
    missing = 0
    posted = 0
    squared = 0
    clock = {row[0]: row for row in panel["clock"]}
    for sec in range(START, END, 15):
        squared += inventory ** 2
        if sec not in clock:
            continue
        _, signal, mark, sides = clock[sec]
        scores = probabilities[panel["market"], sec]
        left = (END - sec) // 15 - 1
        orders = action(policy, inventory, scores, table[left])
        posted += sum(orders)
        for position, sign in [(0, 1), (1, -1)]:
            if not orders[position] or not qualifies(sides[position], scenario):
                continue
            inventory += sign
            filled += 1
            gross += sign * (panel["outcome"] - signal[position] / 10000) * LOT
            if mark:
                marked += sign * (mark[0] / 20000 - signal[position] / 10000) * LOT
            else:
                missing += 1
        if abs(inventory) > LIMIT:
            raise ArithmeticError("Inventory constraint breached")
    return {
        "fills": filled, "posted": posted, "marked": marked, "settlement": gross,
        "unmarked": missing, "inventory_sq": squared, "ending_abs": abs(inventory),
        "objective": marked - (RISK * squared + TERMINAL * inventory ** 2) * LOT / 100,
    }


def score(records):
    daily = defaultdict(Counter)
    for record in records:
        daily[record["day"]].update(record["values"])
    return daily


def run():
    forecasts = read_json(RESULTS / "maker_predictions.json.gz")
    probabilities = defaultdict(list)
    for day, market, sec, side, own_p, own_m, full_p, full_m in forecasts:
        group = probabilities[market, sec]
        if (side, len(group)) not in ((1, 0), (-1, 1)):
            raise ValueError("Bad prediction pairing")
        group.append(((own_p, own_m), (full_p, full_m)))
    data = list(panels())
    training = [panel for panel in data if period(panel["day"]) == "train"]
    test = [panel for panel in data if period(panel["day"]) == "test"]
    table, rates = continuation(training)
    output = {"training": rates}
    daily_rows = []
    for scenario in SCENARIOS:
        totals = {}
        for policy in ("always", "positive", "own_control", "full_control"):
            records = []
            for panel in test:
                values = simulate(panel, probabilities, table, policy, scenario)
                records.append({"day": panel["day"], "values": values})
            daily = score(records)
            if policy == "always":
                reference = daily
            if policy == "own_control":
                own = daily
            days = sorted(daily)
            aggregate = {key: sum(daily[day][key] for day in days) for key in daily[days[0]]}
            for key in ("settlement", "marked", "objective"):
                changes = [daily[day][key] - reference[day][key] for day in days]
                aggregate[key + "_daily_difference"] = fmean(changes)
                aggregate[key + "_ci"] = block_interval(changes)
            if policy == "full_control":
                changes = [daily[day]["settlement"] - own[day]["settlement"] for day in days]
                aggregate["vs_own_settlement"] = fmean(changes)
                aggregate["vs_own_ci"] = block_interval(changes)
            totals[policy] = aggregate
            for day in days:
                daily_rows.append({"day": day, "scenario": scenario, "policy": policy, **daily[day]})
        print(scenario, [(key, row["fills"], round(row["marked"], 2),
                          round(row["settlement"], 2)) for key, row in totals.items()])
        output[scenario] = totals
    write_csv("control_daily.csv", daily_rows)
    (RESULTS / "control.json").write_text(json.dumps(output, indent=2) + "\n")


if __name__ == "__main__":
    run()
