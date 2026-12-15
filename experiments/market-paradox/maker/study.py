import csv

from panel import RESULTS


def write_csv(name, records):
    if not records:
        return
    with (RESULTS / name).open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(records[0]))
        writer.writeheader()
        writer.writerows(records)
