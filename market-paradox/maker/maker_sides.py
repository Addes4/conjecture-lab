"""Check trade signs against the taker-only trade feed. Never save wallet data."""

import json
from collections import Counter
from datetime import date
from urllib.parse import urlencode

from catalog import ASSETS, get, read_json
from maker_extract import STORE
from panel import contracts
from study import write_csv


def fetch_pages(condition, minimum):
    url = "https://data-api.polymarket.com/v2/trades?"
    query = {"condition": condition, "taker_only": "true", "limit": 1000}
    for _ in range(6):
        data = json.loads(get(url + urlencode(query)))
        rows = data["data"]
        yield from rows
        cursor = data["pagination"].get("next_cursor")
        if not cursor or not rows or min(int(row["timestamp"]) for row in rows) < minimum:
            break
        query = {"cursor": cursor}


def check(day, symbol, kind):
    prints = read_json(STORE / f"{day}.json.gz")["trades"]
    definitions = {row["id"]: row for row in contracts(symbol, day) if row["kind"] == kind}
    frequency = Counter(trade[2] for trade in prints if trade[2] in definitions)
    if not frequency:
        return []
    key = frequency.most_common(1)[0][0]
    contract = definitions[key]
    raw = {trade[-1]: trade for trade in prints if trade[2] == key}
    minimum = int((day - date(1970, 1, 1)).days * 86400 + 13 * 3600) - 120
    result = []
    for row in fetch_pages(contract["condition"], minimum):
        tx = row["transaction_hash"].lower().removeprefix("0x")
        if tx in raw:
            trade = raw.pop(tx)
            price = float(row["price"])
            if row["side"] not in ("BUY", "SELL"):
                raise ValueError("Unexpected trade side")
            sign = 1 if row["side"] == "BUY" else -1
            if contract["tokens"].index(str(row["token_id"])) == 1:
                price = 1 - price
                sign = -sign
            result.append({"day": day, "asset": symbol, "kind": kind, "market": key,
                           "sign_agrees": int(sign == trade[3]),
                           "absolute_price_error": abs(trade[4] / 10000 - price)})
    return result


def run():
    records = []
    for day in (date(2026, 10, 15), date(2026, 11, 12), date(2026, 12, 9)):
        for symbol in ASSETS:
            for kind in ("price", "above"):
                try:
                    records.extend(check(day, symbol, kind))
                except (OSError, KeyError, ValueError) as error:
                    print(day, symbol, kind, str(error)[:180])
    if not records:
        raise ValueError("No matched trade summaries")
    write_csv("maker_sides.csv", records)
    print("Matched taker directions:", sum(row["sign_agrees"] for row in records), "/", len(records))
    print("Price within one cent:", sum(row["absolute_price_error"] <= .01 for row in records))


if __name__ == "__main__":
    run()
