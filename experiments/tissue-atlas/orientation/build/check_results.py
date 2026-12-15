"""Quick offline audit of saved results. No imports from the fitting code."""

import csv
import json
import math
from pathlib import Path
from statistics import mean, median


RESULTS = Path(__file__).resolve().parents[1]
DATA = RESULTS.parent / "research"


def read_csv(path):
    with path.open() as handle:
        return list(csv.DictReader(handle))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def certificate_summary(suffix):
    tables = read_csv(RESULTS / f"certificates{suffix}.csv")
    witnesses = json.loads((RESULTS / f"witnesses{suffix}.json").read_text())
    require(len(tables) == len(witnesses) == 96, "Expected 48 pairs and two methods")
    masses = {}
    for row, witness in zip(tables, witnesses):
        for field in ("reference", "moving", "method"):
            require(row[field] == witness[field], "Witness key mismatch")
        key = (row["reference"], row["moving"], row["method"])
        mass = float(row["erased_mass"])
        amounts = list(witness["witness"].values())
        require(key not in masses and 0 <= mass <= 1, "Bad radius or duplicate row")
        require(all(amount >= 0 for amount in amounts), "Negative deletion")
        require(abs(sum(amounts) - mass) < 1e-10, "Witness mass differs from table")
        require(float(row["max_duality_error"]) < 1e-10, "Large duality gap")
        masses[key] = mass
    return masses


def main():
    coarse = certificate_summary("")
    dense = certificate_summary("-dense")
    require(coarse.keys() == dense.keys(), "Grid keys differ")
    require(all(dense[key] <= coarse[key] + 1e-10 for key in dense), "Grid monotonicity failed")
    for name, expected in [("molecular", 0.491077), ("shape", 0.049734)]:
        midpoint = median(value for key, value in dense.items() if key[2] == name)
        require(math.isclose(midpoint, expected, abs_tol=1e-6), "Dense median changed")
        print(f"Dense {name}: {midpoint:.6f}")
    for model, expected in [("expressionVotes", 107), ("compass", 46)]:
        trials = [row for row in read_csv(DATA / "oblique.csv") if row["model"] == model]
        unique = {(row["left"], row["right"], row["cut_direction"]) for row in trials}
        passed = sum(float(row["angle_error_degrees"]) <= 10 for row in trials)
        require(len(unique) == len(trials) == 112 and passed == expected, "Crop trials changed")
        print(f"{model}: {passed}/112 within 10 degrees")
    audit = read_csv(RESULTS / "refit-pairs.csv")
    adjacent = [row for row in audit if row["protocol"] == "adjacent_diagonal"]
    above = sum(int(row["over_10"]) for row in adjacent if float(row["radius"]) > 0.35)
    require(len(adjacent) == 28 and above == 5, "Refit threshold result changed")
    print(f"Adjacent errors over 10 degrees despite radius > 0.35: {above}")
    for model, expected in [("expressionVotes", 0.808), ("compass", 0.601)]:
        trials = [row for row in read_csv(DATA / "cortex.csv")
                  if row["method"] == model and row["cut_direction"] != "intact"]
        agreement = mean(float(row["agreement"]) for row in trials)
        require(len(trials) == 24 and round(agreement, 3) == expected, "Cortex summary changed")
        print(f"{model}: cropped cortex agreement {agreement:.1%}")


if __name__ == "__main__":
    main()
