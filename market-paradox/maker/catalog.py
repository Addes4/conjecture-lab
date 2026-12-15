"""Freeze the public Gamma cohort independently of the book observations."""

import argparse
import gzip
import json
import time
from concurrent.futures import ThreadPoolExecutor
from datetime import date, timedelta
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parent
CACHE = ROOT / "cache"
ASSETS = {"BTC": "bitcoin", "ETH": "ethereum", "SOL": "solana", "XRP": "xrp"}
FIRST = date(2026, 8, 16)
LAST = date(2026, 12, 13)


def days(first=FIRST, last=LAST):
    for offset in range((last - first).days + 1):
        yield first + timedelta(days=offset)


def get(url):
    for attempt in range(4):
        try:
            request = Request(url, headers={"User-Agent": "MarketParadox/1.0"})
            with urlopen(request, timeout=60) as response:
                return response.read()
        except OSError as error:
            if attempt == 3 or getattr(error, "code", None) in (400, 403, 404):
                raise
            time.sleep(2 ** attempt)


def get_slug(asset, kind, day):
    return f"{ASSETS[asset]}-{kind}-on-{day:%B}-{day.day}-{day.year}".lower()


def read_json(path):
    with gzip.open(path, "rt") as stream:
        return json.load(stream)


def save_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    staging = path.with_suffix(".partial")
    with gzip.open(staging, "wt") as stream:
        json.dump(data, stream, separators=(",", ":"))
    staging.replace(path)


def fetch_event(slug):
    path = CACHE / "events" / f"{slug}.json.gz"
    if path.exists():
        return True
    try:
        data = json.loads(get(f"https://gamma-api.polymarket.com/events/slug/{slug}"))
        if data["slug"] != slug:
            raise ValueError("Mismatched slug")
        save_json(path, data)
        return True
    except HTTPError as error:
        if error.code != 404:
            print(slug, error, flush=True)
        return False
    except (ValueError, OSError, KeyError) as error:
        print(slug, error, flush=True)
        return False


def event(asset, kind, day):
    path = CACHE / "events" / f"{get_slug(asset, kind, day)}.json.gz"
    if path.exists():
        return read_json(path)
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=date.fromisoformat, default=FIRST)
    parser.add_argument("--last", type=date.fromisoformat, default=LAST)
    args = parser.parse_args()
    tasks = [get_slug(asset, kind, day) for day in days(args.first, args.last)
             for asset in ASSETS for kind in ("above", "price")]
    with ThreadPoolExecutor(max_workers=4) as pool:
        print(f"Retrieved {sum(pool.map(fetch_event, tasks))} of {len(tasks)} events")
