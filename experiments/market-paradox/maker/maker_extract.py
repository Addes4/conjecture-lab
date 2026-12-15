"""Re-extract transaction prints and observed top-level size from pinned archive hours."""

import argparse
import csv
import hashlib
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

from catalog import ASSETS, CACHE, LAST, days, get, save_json
from impulse_data import FIRST, start_seconds
from panel import RESULTS, contracts


STORE = CACHE / "maker"
TRADES = """
SELECT lower(hex(market)), lower(hex(asset_id)), epoch_ms(timestamp) - $base,
       recv_lag_ms, side, cast(price * 10000 AS INTEGER),
       cast(cast(size AS DECIMAL(28,6)) * 1000000 AS BIGINT), lower(hex(transaction_hash))
FROM read_parquet($path)
WHERE event_type = 'last_trade_price' AND market IN (SELECT unhex(unnest($ids)))
ORDER BY timestamp, row_ordinal
"""

# A level change reports absolute remaining quantity, not a cancellation count.
# Only use records with known size at the best quote, and match the price again
# at decision time. Unknown queue size must not turn into front-of-queue status.
SIZES = """
WITH changes AS (
    SELECT market, asset_id, side, price, size, timestamp, recv_lag_ms, row_ordinal
    FROM read_parquet($path)
    WHERE event_type = 'price_change' AND market IN (SELECT unhex(unnest($ids)))
      AND ((side = 'BUY' AND price = best_bid) OR (side = 'SELL' AND price = best_ask))
    UNION ALL
    SELECT market, asset_id, 'BUY', bids[1].price, bids[1].size, timestamp, recv_lag_ms, row_ordinal
    FROM read_parquet($path)
    WHERE event_type = 'book' AND market IN (SELECT unhex(unnest($ids)))
    UNION ALL
    SELECT market, asset_id, 'SELL', asks[1].price, asks[1].size, timestamp, recv_lag_ms, row_ordinal
    FROM read_parquet($path)
    WHERE event_type = 'book' AND market IN (SELECT unhex(unnest($ids)))
), stamped AS (
    SELECT *, epoch_ms(timestamp) - $base AS ms FROM changes
    WHERE size > 0 AND price > 0 AND price < 1 AND recv_lag_ms IS NOT NULL
), ranked AS (
    SELECT *, (ms + greatest(0, recv_lag_ms) + 999) // 1000 AS available
    FROM stamped WHERE ms >= 0
)
SELECT lower(hex(market)), lower(hex(asset_id)), side, available, ms, row_ordinal,
       cast(price * 10000 AS INTEGER), cast(cast(size AS DECIMAL(28,6)) * 1000000 AS BIGINT)
FROM ranked
QUALIFY row_number() OVER
    (PARTITION BY market, asset_id, side, available ORDER BY ms DESC, row_ordinal DESC) = 1
"""


def yes_coordinates(row, token, side, tick):
    """Return direction from the perspective of a YES taker (+1 buy, -1 sell)."""
    if side not in ("BUY", "SELL") or not 0 < tick < 10000:
        raise ValueError("Unexpected direction or price")
    direction = 1 if side == "BUY" else -1
    token_index = row["tokens"].index(str(int(token, 16)))
    if token_index == 1:
        return -direction, 10000 - tick
    return direction, tick


def sources():
    grouped = defaultdict(list)
    with (RESULTS / "impulse_sources.csv").open() as stream:
        for record in csv.DictReader(stream):
            url = record["url"]
            if url.endswith(".parquet"):
                grouped[url.split("/")[-3]].append(record)
    return grouped


def extract(task):
    import duckdb

    day, files = task
    output = STORE / f"{day}.json.gz"
    if output.exists():
        return True
    mapping = {row["condition"][2:]: row for asset in ASSETS for row in contracts(asset, day)}
    prints = {}
    queues = defaultdict(list)
    base = start_seconds(day) * 1000
    duplicates = 0
    excluded = Counter()
    for source in files:
        with TemporaryDirectory(dir=STORE) as directory:
            path = Path(directory) / "events.parquet"
            path.write_bytes(get(source["url"]))
            with path.open("rb") as stream:
                if hashlib.file_digest(stream, "sha256").hexdigest() != source["sha256"]:
                    raise ValueError("Re-issued or corrupt file")
            params = {"path": str(path), "base": base, "ids": list(mapping)}
            with duckdb.connect(config={"threads": 2, "memory_limit": "1200MB",
                                        "temp_directory": directory}) as conn:
                trades = conn.execute(TRADES, params).fetchall()
                sizes = conn.execute(SIZES, params).fetchall()
        for condition, token, ms, lag, side, tick, size, tx in trades:
            if not tx:
                excluded["missing_hash"] += 1
                continue
            if not 0 <= ms < 3600000:
                excluded["outside_hour"] += 1
                continue
            if lag is None or not size or size < 0:
                excluded["bad_fields"] += 1
                continue
            market = mapping[condition]
            sign, price = yes_coordinates(market, token, side, tick)
            trade = [ms, max(0, lag), market["id"], sign, price, size, tx]
            if tx in prints:
                if prints[tx][2:6] != trade[2:6]:
                    raise ValueError("Conflicting trade summaries in one transaction")
                duplicates += 1
                continue
            prints[tx] = trade
        for condition, token, side, sec, stamp, ordinal, tick, size in sizes:
            market = mapping[condition]
            sign, price = yes_coordinates(market, token, side, tick)
            queues[f"{market['id']}:{sign}"].append([sec, stamp, ordinal, price, size])

    data = {}
    for key, changes in queues.items():
        accepted = []
        latest = (-1, -1)
        for sec, stamp, order, tick, size in sorted(changes):
            if (stamp, order) <= latest:
                continue
            latest = stamp, order
            if accepted and sec == accepted[-1][0]:
                accepted.pop()
            accepted.append([sec, stamp, tick, size])
        data[key] = accepted
    save_json(output, {"trades": sorted(prints.values()), "queues": data,
                       "duplicates": duplicates, "excluded": excluded,
                       "files": [row["sha256"] for row in files]})
    return True


def acquire(task):
    try:
        return extract(task)
    except Exception as error:
        print(task[0], str(error)[:300], flush=True)
        return False


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pilot", action="store_true")
    args = parser.parse_args()
    STORE.mkdir(exist_ok=True, parents=True)
    files = sources()
    tasks = [(day, files[str(day)]) for day in days(FIRST, FIRST if args.pilot else LAST)]
    if not all(group for day, group in tasks):
        raise ValueError("No pinned archive hour for some dates")
    with ThreadPoolExecutor(max_workers=2) as pool:
        complete = sum(pool.map(acquire, tasks))
    print("Maker hours extracted:", complete, "/", len(tasks))
    if complete != len(tasks):
        raise SystemExit(1)
