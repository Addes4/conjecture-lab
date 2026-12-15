"""Build pre-trade and fixed-clock observations. No exchange identities in outputs."""

import hashlib
import json
import math
from bisect import bisect_right
from collections import Counter, defaultdict
from datetime import time, datetime, timezone

from catalog import ASSETS, LAST, days, read_json, save_json
from impulse_data import FIRST, LOCAL
from maker_extract import STORE
from panel import EASTERN, RESULTS, contracts
from study import write_csv
from windows import latest, sensitivity


FROZEN = RESULTS / "maker"
THRESHOLD = "2026-11-04"
TEST = "2026-11-14"
MARKS = (5, 30, 60)
START = 120
END = 3525


def period(day):
    if day < THRESHOLD:
        return "train"
    if day < TEST:
        return "validation"
    return "test"


def dollar_quote(quote):
    return (quote[0] + quote[1]) / 20000


def available(stream, sec):
    update = latest(stream, sec)
    if update and update[2] <= 60000:
        return update
    return None


def ahead(stream, sec, price):
    """Only the last observed size at the quoted level; no FIFO inference."""
    pos = bisect_right(stream, sec, key=lambda row: row[0]) - 1
    if pos < 0:
        return None
    received, stamp, tick, micro = stream[pos]
    if sec * 1000 - stamp > 10000 or tick != price:
        return None
    return micro / 1000000


def filter_step(value, variance, midpoint, width):
    noise = max(.0025, width / math.sqrt(12)) ** 2
    gain = variance / (variance + noise)
    return value + gain * (midpoint - value), (1 - gain) * variance


def signal_path(book, lower, upper, spot, low, high, seconds_left, volatility):
    """Causal local level estimate, with a new observation only on a quote change."""
    value = .5
    variance = .25
    previous = [None, None]
    signals = {}
    for sec in range(3601):
        variance = min(.25, variance + .002 ** 2)
        direct = available(book, sec)
        left = available(lower, sec)
        right = available(upper, sec)
        measures = [None, None]
        if direct:
            measures[0] = direct[0], direct[1]
        if left and right:
            measures[1] = left[0] - right[1], left[1] - right[0]
        for position, bounds in enumerate(measures):
            if bounds and bounds != previous[position]:
                center = min(1, max(0, sum(bounds) / 20000))
                width = (bounds[1] - bounds[0]) / 10000
                value, variance = filter_step(value, variance, center, width)
                previous[position] = bounds
        if not all(measures) or sec < START - 10:
            continue
        mid = dollar_quote(direct)
        proxy = max(0, dollar_quote(left) - dollar_quote(right))
        scale = volatility * math.sqrt((seconds_left - sec) / 86400)
        delta = sensitivity(spot[sec], low, high, scale) / (scale * math.sqrt(2 * math.pi))
        # Use the last fully closed second, before the hypothetical quote.
        short = math.log(spot[sec] / spot[sec - 5]) * delta
        slow = math.log(spot[sec] / spot[sec - 60]) * delta
        signals[sec] = [
            direct[0], direct[1], direct[2], round(proxy, 6),
            measures[1][1] - measures[1][0], max(left[2], right[2]),
            round(value, 7), round(math.sqrt(variance), 7),
            round(short, 7), round(slow, 7),
        ]
    return signals


def mark(book, sec):
    quote = available(book, sec)
    if quote is None:
        return None
    return [quote[0] + quote[1], quote[2]]


def capture_prints(trades, book, path, counts):
    observed = []
    for trade in trades:
        ms, lag, direction, tick, micro = trade
        if not START <= ms / 1000 < END:
            continue
        counts["in_window"] += 1
        before = ms // 1000 - 1
        if before not in path:
            counts["incomplete_features"] += 1
            continue
        marks = [mark(book, (ms + 999) // 1000 + seconds) for seconds in MARKS]
        if not marks[1]:
            counts["missing_30s"] += 1
        observed.append([*trade, path[before], path.get(before - 4), marks])
    return observed


def race(book, trades, sec, direction, tick, horizon=10):
    """Trade against our side, observable quote replacement, or administrative censor."""
    side = 0 if direction == 1 else 1
    start = bisect_right(trades, 1000 * sec, key=lambda trade: trade[0])
    prints = []
    first = None
    first_tie = False
    end = horizon
    cause = "horizon"
    for elapsed in range(1, horizon + 1):
        edge = (sec + elapsed) * 1000
        quote = available(book, sec + elapsed)
        changed = not quote or quote[side] != tick
        while start < len(trades) and trades[start][0] <= edge:
            ms, lag, sign, price, amount = trades[start]
            start += 1
            if sign != -direction or direction * (price - tick) > 0:
                continue
            prints.append([ms - sec * 1000, price, amount, int(changed)])
            if first is None:
                first = elapsed
                first_tie = changed
        if changed:
            end = elapsed
            cause = "replace" if quote else "lost"
            break
    return {
        "time": first or end, "cause": "touch" if first else cause,
        "ambiguous": int(first_tie), "end": end, "stop": cause, "prints": prints,
    }


def capture_clock(key, trades, book, path, queues):
    observed = []
    for sec in range(START, END, 15):
        if sec not in path:
            continue
        signal = path[sec]
        sides = []
        for direction, tick in [(1, signal[0]), (-1, signal[1])]:
            queue = ahead(queues.get(f"{key}:{direction}", []), sec, tick)
            observation = race(book, trades, sec, direction, tick)
            observation["ahead"] = queue
            sides.append(observation)
        observed.append([sec, signal, mark(book, sec + 30), sides])
    return observed


def market_rows(day, symbol, quote_data, extracted, grouped, counts):
    from windows import VOL

    day_start = datetime.combine(day, time(13), timezone.utc)
    end = datetime.combine(day, time(12), EASTERN)
    remaining = (end - day_start).total_seconds()
    rates = read_json(LOCAL / f"{day}-{symbol}.json.gz")["prices"]
    definitions = contracts(symbol, day)
    digital = {row["low"]: row for row in definitions if row["kind"] == "above"}
    for row in definitions:
        if row["kind"] != "price":
            continue
        key = row["id"]
        trades = grouped[key]
        counts["range_prints"] += len(trades)
        if row["low"] not in digital or row["high"] not in digital:
            continue
        left_id = digital[row["low"]]["id"]
        right_id = digital[row["high"]]["id"]
        counts["matched_prints"] += len(trades)
        book = quote_data.get(key, [])
        if not book or not quote_data.get(left_id) or not quote_data.get(right_id):
            continue
        path = signal_path(book, quote_data[left_id], quote_data[right_id], rates,
                           row["low"] / 100, row["high"] / 100, remaining, VOL[symbol])
        observed = capture_prints(trades, book, path, counts)
        clock = capture_clock(key, trades, book, path, extracted["queues"])
        counts["print_features"] += len(observed)
        counts["clock_pairs"] += len(clock)
        counts["known_queue"] += sum(side["ahead"] is not None for row in clock for side in row[3])
        # For history features use receipt time, not the venue clock alone.
        messages = sorted([ms + lag, sign] for ms, lag, sign, tick, size in trades)
        yield {
            "day": str(day), "symbol": symbol, "market": key, "outcome": row["outcome"],
            "low": row["low"], "high": row["high"], "messages": messages,
            "prints": observed, "clock": clock,
        }


def build_day(day):
    extracted = read_json(STORE / f"{day}.json.gz")
    quotes = read_json(LOCAL / f"{day}-books.json.gz")["quotes"]
    grouped = defaultdict(list)
    counts = Counter(extracted.get("excluded", {}))
    counts["transactions"] = len(extracted["trades"])
    for ms, lag, key, sign, tick, size, tx in extracted["trades"]:
        grouped[key].append([ms, lag, sign, tick, size])
    rows = []
    for symbol in ASSETS:
        rows.extend(market_rows(day, symbol, quotes, extracted, grouped, counts))
    return rows, counts


def freeze():
    FROZEN.mkdir(exist_ok=True)
    coverage = []
    for day in days(FIRST, LAST):
        rows, counts = build_day(day)
        path = FROZEN / f"{day}.json.gz"
        save_json(path, rows)
        digest = hashlib.sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest()
        coverage.append({"day": day, "split": period(str(day)), "sha256": digest,
                         "markets": len(rows), **counts})
    keys = list(dict.fromkeys(key for row in coverage for key in row))
    write_csv("maker_coverage.csv", [{key: row.get(key, 0) for key in keys} for row in coverage])
    print({key: sum(row.get(key, 0) for row in coverage) for key in keys[3:]})


def panels():
    for day in days(FIRST, LAST):
        yield from read_json(FROZEN / f"{day}.json.gz")


if __name__ == "__main__":
    freeze()
