"""Exact one-sided deletion radii for the specified finite pose challenge."""

import argparse
import csv
import json
import math
from pathlib import Path
import subprocess

import numpy as np


HERE = Path(__file__).resolve().parent
WIDTH = 0.19


def breakdown(mass, differences):
    """One row per rival. Positive differences favor the reference pose."""
    order = np.argsort(-differences, axis=1, kind="stable")
    sorted_delta = np.take_along_axis(differences, order, axis=1)
    sorted_mass = mass[order]
    # Work from the weakest positive contributions. Negative contributions
    # are a budget for what may remain. This avoids subtracting two large
    # nearly equal gains to decide whether a small last term matters.
    positive = sorted_mass * np.maximum(0, sorted_delta)
    budget = (sorted_mass * np.maximum(0, -sorted_delta)).sum(axis=1)
    suffix = np.cumsum(positive[:, ::-1], axis=1)[:, ::-1]
    must_delete = (suffix > budget[:, None]) & (sorted_delta > 0)
    crossing = must_delete.sum(axis=1) - 1
    active = crossing >= 0
    rows = np.flatnonzero(active)
    cut = crossing[rows]
    tail = np.pad(suffix, ((0, 0), (0, 1)))
    remaining = (budget[rows] - tail[rows, cut + 1]) / sorted_delta[rows, cut]
    deleted = np.where(must_delete, sorted_mass, 0.0)
    deleted[rows, cut] -= np.clip(remaining, 0, sorted_mass[rows, cut])
    # If nothing favors the competitor, every strictly positive term
    # must disappear, regardless of its size. Zero terms may remain.
    one_sided = (sorted_delta >= 0).all(axis=1)
    deleted[one_sided] = sorted_mass[one_sided] * (sorted_delta[one_sided] > 0)
    radii = deleted.sum(axis=1)
    winner = int(np.argmin(radii))
    witness = np.empty_like(mass)
    witness[order[winner]] = deleted[winner]
    # Matching primal witness and dual lower bound certify the minimum
    # across all rivals, not just the particular witness returned.
    # Evaluate sum_i a_i min(1, lambda*d_i) directly. The equivalent
    # difference of dual terms loses precision for large multipliers.
    lower = np.zeros_like(radii)
    threshold = sorted_delta[rows, cut, None]
    lower[rows] = (np.minimum(differences[rows], threshold) / threshold) @ mass
    if not np.allclose(radii, lower, atol=1e-10, rtol=0):
        raise AssertionError("Primal and dual radii differ")
    if (mass - witness) @ differences[winner] > 1e-10:
        raise AssertionError("Deletion witness failed")
    return winner, witness, float(np.max(np.abs(radii - lower)))


def arrays(node):
    regions = node["regions"]
    mass = np.array([r["mass"] for r in regions])
    xy = np.array([[r["x"], r["y"]] for r in regions])
    profile = np.array([r["expression"] for r in regions])
    centered = profile - mass @ profile
    variance = mass @ (centered ** 2)
    # votes.mjs thresholds standard deviation, not variance.
    deviation = np.sqrt(variance)
    centered[:, deviation < 1e-8] = 0
    standardized = centered / np.maximum(deviation, 1e-8)
    lengths = np.linalg.norm(standardized, axis=1)
    return xy, mass, standardized / np.where(lengths > 0, lengths, 1)[:, None]


def rival_grid(source, model, scale, dense):
    center = np.array([source["center"]["x"], source["center"]["y"]])
    xy = np.array([[row["x"], row["y"]] for row in source["regions"]])
    angle = math.atan2(model["sin"], model["cos"])
    location = np.array([model["dx"], model["dy"]])
    rotation = np.array([[model["cos"], -model["sin"]], [model["sin"], model["cos"]]])
    pivot = center @ rotation.T + location
    specs = [(0, 0, 0)]
    angle_step = 5 if dense else 10
    limit = 4 if dense else 2
    spacing = 0.1 if dense else 0.2
    for degrees in range(90, 271, angle_step):
        for dx in range(-limit, limit + 1):
            for dy in range(-limit, limit + 1):
                specs.append((degrees, dx * spacing, dy * spacing))
    poses = []
    for degrees, dx, dy in specs:
        theta = angle + math.radians(degrees)
        cos = math.cos(theta)
        sin = math.sin(theta)
        rotated = (xy - center) @ np.array([[cos, sin], [-sin, cos]])
        poses.append(rotated + pivot + np.array([dx, dy]) * scale)
    return specs, np.array(poses)


def evaluate(pair, dense=False):
    source = pair["source"]
    target = pair["target"]
    scale = target["radius"]
    _, mass, features = arrays(source)
    fixed, weights, reference = arrays(target)
    specs, poses = rival_grid(source, pair["model"], scale, dense)
    affinity = 0.35 + features @ reference.T
    shape = []
    molecular = []
    for start in range(0, len(poses), 16):
        displacement = poses[start:start + 16, :, None, :] - fixed[None, None, :, :]
        squared = (displacement ** 2).sum(axis=3) / (scale * WIDTH) ** 2
        kernel = np.where(squared < 20, np.exp(-0.5 * squared), 0)
        shape.extend(kernel @ weights)
        molecular.extend((kernel * affinity) @ weights)
    for method, scores in (("shape", shape), ("molecular", molecular)):
        differences = scores[0] - np.asarray(scores[1:])
        winner, removal, error = breakdown(mass, differences)
        angle, dx, dy = specs[winner + 1]
        yield {
            "donor": pair["donor"], "reference": target["id"], "moving": source["id"],
            "separation": pair["separation"], "method": method,
            "erased_mass": float(removal.sum()), "rival_degrees": angle,
            "dx_over_radius": dx, "dy_over_radius": dy,
            "initial_gap": float(differences[winner] @ mass),
            "max_duality_error": error, "pose_search_margin": pair["margin"],
            "witness": {str(i): float(value) for i, value in enumerate(removal) if value > 0},
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dense", action="store_true")
    args = parser.parse_args()
    suffix = "-dense" if args.dense else ""
    output = subprocess.check_output(["node", HERE / "regions.mjs"], text=True)
    rows = []
    for line in output.splitlines():
        rows.extend(evaluate(json.loads(line), args.dense))
    assert len(rows) == 96
    destination = HERE.parent
    (destination / f"witnesses{suffix}.json").write_text(json.dumps(rows, indent=2) + "\n")
    with (destination / f"certificates{suffix}.csv").open("w") as handle:
        columns = [key for key in rows[0] if key != "witness"]
        writer = csv.DictWriter(handle, fieldnames=columns, extrasaction="ignore", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    for method in ("shape", "molecular"):
        masses = np.array([row["erased_mass"] for row in rows if row["method"] == method])
        print(method, "min, q25, median, q75, max:", np.quantile(masses, [0, .25, .5, .75, 1]))
        print("zero-radius pairs:", sum(masses < 1e-12))
    print("maximum primal-dual discrepancy:", max(row["max_duality_error"] for row in rows))


if __name__ == "__main__":
    main()
