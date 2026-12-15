"""Build a one-second panel from observed messages, never the prebuilt opening states."""

import argparse
import csv
import hashlib
import io
import json
import zipfile
from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime, time, timezone
from pathlib import Path
from tempfile import TemporaryDirectory

from catalog import ASSETS, CACHE, LAST, days, get, save_json
from panel import contracts


FIRST = date(2026, 10, 15)
LOCAL = CACHE / "impulse"
PREFIX = "https://dl.pendulumflow.com/v3.1"


def start_seconds(day):
    return int(datetime.combine(day, time(13), timezone.utc).timestamp())


def binance(asset, day):
    path = LOCAL / f"{day}-{asset}.json.gz"
    if path.exists():
        return
    name = f"{asset}USDT-1s-{day}"
    url = f"https://data.binance.vision/data/spot/daily/klines/{asset}USDT/1s/{name}.zip"
    payload = get(url)
    digest = hashlib.sha256(payload).hexdigest()
    if digest != get(url + ".CHECKSUM").decode().split()[0]:
        raise ValueError("Binance file checksum mismatch")
    start = start_seconds(day)
    prices = [None] * 3601
    with zipfile.ZipFile(io.BytesIO(payload)) as archive:
        with archive.open(name + ".csv") as stream:
            for row in csv.reader(io.TextIOWrapper(stream)):
                end_us = int(row[6]) + 1
                second = end_us // 1000000 - start
                if second < 0:
                    continue
                if second > 3600:
                    break
                if end_us % 1000000 or end_us - int(row[0]) != 1000000 or prices[second] is not None:
                    raise ValueError("Unexpected second boundary")
                prices[second] = float(row[4])
    if any(value is None or value <= 0 for value in prices):
        raise ValueError("Missing Binance price")
    save_json(path, {"prices": prices, "url": url, "sha256": digest, "bytes": len(payload)})


# Each message supplies the full best pair. For an observed NO quote we use
# (1-ask, 1-bid), not an invented arrival time for an unobserved mirror.
QUERY = """
WITH events AS (
    SELECT market, asset_id,
           epoch_ms(timestamp) - $base AS stamp,
           greatest(0, recv_lag_ms) AS lag_ms,
           row_ordinal,
           cast(best_bid * 10000 AS INTEGER) AS bid,
           cast(best_ask * 10000 AS INTEGER) AS ask
    FROM read_parquet($file)
    WHERE market IN (SELECT unhex(unnest($conditions)))
      AND event_type IN ('price_change', 'best_bid_ask')
      AND best_bid IS NOT NULL AND best_ask IS NOT NULL
      AND recv_lag_ms IS NOT NULL
), grouped AS (
    SELECT market, (stamp + lag_ms + 999) // 1000 AS second,
           arg_max(struct_pack(token := asset_id, bid := bid, ask := ask,
                               stamp := stamp, lag := lag_ms, ordinal := row_ordinal),
                   (stamp, row_ordinal)) AS quote,
           count(*) AS messages
    FROM events
    WHERE stamp >= 0 AND stamp + lag_ms <= 3600000
    GROUP BY market, second
)
SELECT lower(hex(market)), second, lower(hex(quote.token)), quote.bid, quote.ask,
       quote.stamp, quote.lag, quote.ordinal, messages
FROM grouped
ORDER BY market, second
"""


def quote_rows(path, mapping, day):
    import duckdb

    params = {"file": str(path), "conditions": list(mapping), "base": 1000 * start_seconds(day)}
    with duckdb.connect(config={"threads": 2, "memory_limit": "1100MB"}) as conn:
        return conn.execute(QUERY, params).fetchall()


def books(day):
    path = LOCAL / f"{day}-books.json.gz"
    if path.exists():
        return
    mapping = {}
    for asset in ASSETS:
        for row in contracts(asset, day):
            mapping[row["condition"][2:]] = row
    directory = f"{PREFIX}/{day}/13/"
    manifest = json.loads(get(directory + f"{day}T13.manifest.json"))
    files = [item for item in manifest["files"]
             if item.get("category") == "crypto" and item["role"] == "lean"]
    if not files:
        raise ValueError("No crypto event file")
    grouped = {}
    sources = []
    messages = 0
    for item in files:
        url = directory + item["file"]
        with TemporaryDirectory(dir=LOCAL) as folder:
            raw = Path(folder) / "crypto.parquet"
            raw.write_bytes(get(url))
            with raw.open("rb") as stream:
                digest = hashlib.file_digest(stream, "sha256").hexdigest()
            if digest != item["sha256"]:
                raise ValueError("Archive digest mismatch")
            sources.append({"url": url, "sha256": digest, "bytes": item["size"]})
            rows = quote_rows(raw, mapping, day)
        for condition, sec, token, bid, ask, stamp, lag, order, count in rows:
            messages += count
            row = mapping[condition]
            token_id = str(int(token, 16))
            if token_id not in row["tokens"]:
                raise ValueError("Unexpected asset identifier")
            if token_id == row["tokens"][1]:
                bid, ask = 10000 - ask, 10000 - bid
            grouped.setdefault(row["id"], []).append((sec, stamp, order, bid, ask, lag))
    quotes = {}
    for market, updates in grouped.items():
        accepted = []
        last_stamp = (-1, -1)
        for sec, stamp, order, bid, ask, lag in sorted(updates):
            if (stamp, order) <= last_stamp:
                continue
            last_stamp = (stamp, order)
            if accepted and accepted[-1][0] == sec:
                accepted.pop()
            accepted.append([sec, stamp, bid, ask, lag])
        quotes[market] = accepted
    save_json(path, {"sources": sources, "messages": messages, "quotes": quotes})


def acquire(task):
    day, source = task
    try:
        if source == "books":
            books(day)
        else:
            binance(source, day)
        return True
    except Exception as error:
        print(day, source, str(error)[:240], flush=True)
        return False


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", choices=["books", "spot"], required=True)
    args = parser.parse_args()
    LOCAL.mkdir(parents=True, exist_ok=True)
    targets = ["books"] if args.source == "books" else list(ASSETS)
    tasks = [(day, target) for day in days(FIRST, LAST) for target in targets]
    with ThreadPoolExecutor(max_workers=2) as pool:
        complete = sum(pool.map(acquire, tasks))
    print("Verified", complete, "of", len(tasks))
    if complete != len(tasks):
        raise SystemExit(1)
