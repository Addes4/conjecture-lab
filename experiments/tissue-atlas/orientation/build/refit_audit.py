"""Does intact, fixed-feature evidence predict errors after repartitioning?"""

import csv
from pathlib import Path
from statistics import mean

from scipy.stats import spearmanr


RESULTS = Path(__file__).resolve().parents[1]
DATA = RESULTS.parent / "research"


def read(path):
    with path.open() as handle:
        return list(csv.DictReader(handle))


def write(name, rows):
    with (RESULTS / name).open("w") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def summarize_pair(record, experiments):
    adjacent = record["separation"] == "1"
    rows = experiments["oblique" if adjacent else "votes"]
    trials = [
        row for row in rows
        if row["left"] == record["reference"] and row["right"] == record["moving"]
        and row["model"] == "expressionVotes" and float(row.get("fraction", 0.35)) == 0.35
    ]
    assert len(trials) == 4
    direction = "cut_direction" if adjacent else "removed_edge"
    assert len({trial[direction] for trial in trials}) == 4
    angles = [float(row["angle_error_degrees"]) for row in trials]
    return {
        "donor": record["donor"], "reference": record["reference"], "moving": record["moving"],
        "protocol": "adjacent_diagonal" if adjacent else "skip_axis",
        "radius": float(record["erased_mass"]), "margin": float(record["pose_search_margin"]),
        "worst_angle": max(angles), "mean_angle": mean(angles),
        "worst_rmse": max(float(row["landmark_rmse_um"]) for row in trials),
        "mean_r": mean(float(row["heldout_r"]) for row in trials),
        "over_10": sum(angle > 10 for angle in angles),
        "over_90": sum(angle > 90 for angle in angles),
    }


def correlation(rows, predictor, endpoint):
    return float(spearmanr([r[predictor] for r in rows], [r[endpoint] for r in rows]).statistic)


def main():
    experiments = {name: read(DATA / f"{name}.csv") for name in ("oblique", "votes")}
    pairs = [summarize_pair(row, experiments) for row in read(RESULTS / "certificates-dense.csv")
             if row["method"] == "molecular"]
    assert len(pairs) == len({(row["reference"], row["moving"]) for row in pairs}) == 48
    write("refit-pairs.csv", pairs)
    scores = []
    for protocol in ("adjacent_diagonal", "skip_axis"):
        subset = [row for row in pairs if row["protocol"] == protocol]
        print(protocol, "pairs:", len(subset), "above 10 degrees:", sum(r["over_10"] for r in subset),
              "above 90 degrees:", sum(r["over_90"] for r in subset))
        for predictor in ("radius", "margin"):
            for endpoint in ("worst_angle", "mean_angle", "worst_rmse", "mean_r"):
                omitted = []
                for donor in sorted({row["donor"] for row in subset}):
                    remaining = [row for row in subset if row["donor"] != donor]
                    omitted.append(correlation(remaining, predictor, endpoint))
                rho = correlation(subset, predictor, endpoint)
                scores.append({"protocol": protocol, "predictor": predictor, "endpoint": endpoint,
                               "rho": rho, "leave_one_min": min(omitted), "leave_one_max": max(omitted)})
                print(f"  {predictor:6} {endpoint:11} {rho:+.3f}  [{min(omitted):+.3f}, {max(omitted):+.3f}]")
    write("refit-audit.csv", scores)


if __name__ == "__main__":
    main()
