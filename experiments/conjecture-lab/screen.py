"""Screen public problem indices for claims with a possible finite witness."""

import argparse
import csv
import gzip
import json
import re
import time
from collections import Counter
from pathlib import Path
from urllib.request import Request, urlopen


GITHUB = "https://api.github.com/repos/"
LEFT_REVISION = "af464acf9a2ae3852e96a282d36fe76c9c0a5ff9"
OPEN_REVISION = "d2e3afe62098611fabd7236998acc73f64e4b3b7"
OPEN_PATH = (
    "davisrbr/conjectures-arxiv/contents/data/exports_month_live_20260712/"
    "real_conjectures_gpt-5-mini.jsonl"
)
ATLAS = "https://proofatlas.ai/data/open-problems/top500-v36-status-5.json"
POSED = "https://isitsolved.com/api/posed?status=open&limit=200&offset="


def load(directory, name, url):
    path = directory / name
    if not path.exists():
        headers = {"User-Agent": "MathSurvey/1.0", "Accept": "application/json"}
        if url.startswith(GITHUB):
            headers["Accept"] = "application/vnd.github.raw+json"
        with urlopen(Request(url, headers=headers), timeout=90) as response:
            data = response.read()
        if not name.endswith(".gz") and not name.endswith(".jsonl"):
            json.loads(data)
        with path.open("xb") as output:
            output.write(data)
        time.sleep(2)

    if name.endswith(".gz"):
        with gzip.open(path) as source:
            return json.load(source)
    if name.endswith(".jsonl"):
        return [json.loads(line) for line in path.read_text().splitlines()]
    return json.loads(path.read_bytes())


def left_to_solve(directory):
    def snapshot(name):
        url = GITHUB + "lefttosolve2/open-math-agents/contents/data/" + name
        return load(directory, name, url + "?ref=" + LEFT_REVISION)

    results = load(directory, "solved.json", "https://lefttosolve.com/api/solved")
    # Skip even pending claims. A proof of just a reduction step is different.
    excluded = {row["problem_id"] for row in results["solved"] if not row["step"]}
    for row in snapshot("status_overrides.json")["entries"]:
        if row["status"] != "open":
            excluded.add(row["id"])
    excluded.update(snapshot("settled_elsewhere.json")["entries"])

    for name in ["catalog.json", "extra.json"]:
        for row in snapshot(name)["problems"]:
            key = row["id"]
            state = row.get("erdosState") or "open"
            eligible = row["kind"] in {"open", "unformalized"} and key not in excluded
            if not state.startswith(("open", "falsifiable", "decidable", "verifiable")):
                eligible = False
            url = row["ref"] or "https://lefttosolve.com/p/" + key
            yield "Left", key, url, row["title"], row["statement"], eligible

    for row in snapshot("extra2.json")["rows"]:
        key, title, _, _, statement, url = row[:6]
        yield "Left", key, url, title, statement, key not in excluded
    for row in snapshot("extra3.json.gz")["rows"]:
        key = "mo-" + str(row[0])
        url = "https://mathoverflow.net/questions/" + str(row[0])
        yield "Left", key, url, row[1], row[9], key not in excluded


def sources(directory):
    yield from left_to_solve(directory)
    url = GITHUB + OPEN_PATH + "?ref=" + OPEN_REVISION
    for row in load(directory, "conjectures.jsonl", url):
        eligible = row["label"] == "real_open_conjecture"
        key = row["conjecture_id"]
        yield "OpenConjecture", key, row["abs_url"], row["title"], row["body_tex"], eligible

    for row in load(directory, "proofatlas.json", ATLAS)["records"]:
        eligible = row["displayStatus"] in {"open", "open_with_solved_subcases"}
        url = next(source["url"] for source in row["sources"] if source.get("url"))
        yield "ProofAtlas", row["problemId"], url, row["canonicalTitle"], row["exactTarget"], eligible

    offset = 0
    while True:
        page = load(directory, f"posed-{offset}.json", POSED + str(offset))
        for row in page["items"]:
            eligible = row["status"] == "open"
            yield "Posed", row["id"], row["url"], row["title"], row["statement"], eligible
        offset += len(page["items"])
        if not page["items"] or offset >= page["counts"]["open"]:
            break


def finite_signal(title, statement):
    # These are textual filters, not estimates of truth or novelty.
    text = (title + " " + statement).lower()
    if re.search(r"\b(disproved|refuted|formerly conjectured|counterexamples? to)\b", text):
        return False
    if re.search(r"infinitely many|asymptotic|sufficiently large|\\infty|\\lim\b", statement.lower()):
        return False
    objects = (
        r"graph|tree|colou?ring|maximum degree|matrix|matrices|permutation|"
        r"polynomial|integer|digit|prime|sequence|finite set|numbers?\b"
    )
    claims = r"\b(every|all|any|always|never|only|no|each|maximum|minimum)\b|complete invariant|[<>]=|\\[gl]eq"
    return bool(re.search(objects, text) and re.search(claims, statement.lower()))


def screen(directory, output):
    totals = Counter()
    leads = Counter()
    finite = Counter()
    seen = set()
    writer = csv.writer(output, delimiter="\t", lineterminator="\n")
    writer.writerow(["collection", "id", "possible_finite_witness", "url"])
    for source, key, url, title, statement, eligible in sources(directory):
        totals[source] += 1
        if not eligible or (source, key) in seen:
            continue
        seen.add((source, key))
        leads[source] += 1
        match = finite_signal(title or "", statement or "")
        if match:
            finite[source] += 1
        writer.writerow([source, key, int(match), url])
    print("Collection          Raw  After status/ID filters  Finite signal")
    for source, total in totals.items():
        print(f"{source:16} {total:6} {leads[source]:24} {finite[source]:14}")
    print(f"{'All':16} {sum(totals.values()):6} {sum(leads.values()):24} {sum(finite.values()):14}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path, help="directory for downloaded indices")
    parser.add_argument("output", type=Path, help="new TSV of links and flags")
    args = parser.parse_args()
    args.cache.mkdir(parents=True, exist_ok=True)
    with args.output.open("x", newline="") as output_file:
        screen(args.cache, output_file)
