"""Match daily event rules, resolution windows and binary tokens."""

import json
import re
from datetime import datetime, time
from decimal import Decimal
from functools import lru_cache
from zoneinfo import ZoneInfo

from catalog import ASSETS, ROOT, event


RESULTS = ROOT / "results"
EASTERN = ZoneInfo("America/New_York")


def cents(value):
    price = Decimal(value.replace(",", "")) * 100
    if price != int(price):
        raise ValueError("Strike needs more precision")
    return int(price)


def interval(question, kind, asset, expiry):
    name = ASSETS[asset].title() if asset != "XRP" else asset
    prefix = f"Will the price of {name} be "
    suffix = f" on {expiry:%B} {expiry.day}?"
    if not question.startswith(prefix) or not question.endswith(suffix):
        raise ValueError(question)
    rule = question[len(prefix):-len(suffix)]
    values = [cents(item) for item in re.findall(r"\$([\d,.]+)", rule)]
    if kind == "above" and rule.startswith("above ") and len(values) == 1:
        return values[0], None
    if kind == "price":
        if rule.startswith("less than ") and len(values) == 1:
            return None, values[0]
        if rule.startswith("greater than ") and len(values) == 1:
            return values[0], None
        if rule.startswith("between ") and len(values) == 2 and values[0] < values[1]:
            return tuple(values)
    raise ValueError(question)


def parse_contract(row, asset, kind, expiry):
    source = f"https://www.binance.com/en/trade/{asset}_USDT"
    text = row["description"]
    expected = datetime.combine(expiry, time(12), EASTERN)
    end = datetime.fromisoformat(row["endDate"].replace("Z", "+00:00"))
    if end != expected or row["resolutionSource"] != source:
        raise ValueError("Settlement source or time differs")
    required = [f"Binance 1 minute candle for {asset}/USDT", "12:00 in the ET timezone",
                'final "Close"', "date specified in the title"]
    required.append("higher than" if kind == "above" else "higher range bracket")
    if not all(phrase in text for phrase in required):
        raise ValueError("Unknown settlement language")
    if not row.get("closed") or json.loads(row["outcomes"]) != ["Yes", "No"]:
        raise ValueError("Unsettled or non-binary contract")
    schedule = row["feeSchedule"]
    if (not row["feesEnabled"] or schedule["rate"] != 0.01
            or schedule["exponent"] != 1 or row["orderMinSize"] != 5):
        raise ValueError("Update fee/size assumptions")
    tokens = json.loads(row["clobTokenIds"])
    if row.get("version") == "v2" and row["positionIds"] != tokens:
        raise ValueError("Mismatched v2 positions")
    payout = list(map(int, json.loads(row["outcomePrices"])))
    if payout not in ([0, 1], [1, 0]):
        raise ValueError("Nonbinary settlement")
    low, high = interval(row["question"], kind, asset, expiry)
    return {
        "kind": kind, "low": low, "high": high, "outcome": payout[0],
        "id": row["id"], "condition": row["conditionId"].lower(), "tokens": tokens,
        "wording": "closing at" in text,
    }


@lru_cache(maxsize=None)
def contracts(asset, expiry):
    records = []
    for kind in ("above", "price"):
        group = event(asset, kind, expiry)
        if not group:
            raise ValueError(f"Missing event: {asset} {expiry} {kind}")
        records.extend(parse_contract(row, asset, kind, expiry) for row in group["markets"])
    if len({row["wording"] for row in records}) != 1:
        raise ValueError("Cannot mix opening and closing candle wording")
    brackets = sorted((row for row in records if row["kind"] == "price"),
                      key=lambda row: row["low"] or 0)
    if brackets[0]["low"] is not None or brackets[-1]["high"] is not None:
        raise ValueError("Missing outer brackets")
    if any(left["high"] != right["low"] for left, right in zip(brackets, brackets[1:])):
        raise ValueError("Noncontiguous partition")
    if sum(row["outcome"] for row in brackets) != 1:
        raise ValueError("Inconsistent range outcome")
    return records
