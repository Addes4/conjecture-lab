from collections import defaultdict
from statistics import fmean

from forecast import block_interval


def estimate(rows, field, day_key="expiry"):
    grouped = defaultdict(list)
    for item in rows:
        if item[field] is not None:
            grouped[item[day_key]].append(item[field])
    series = [fmean(values) for day, values in sorted(grouped.items())]
    return {"n": sum(map(len, grouped.values())), "days": len(series),
            "mean": fmean(series) if series else None, "ci": block_interval(series)}
