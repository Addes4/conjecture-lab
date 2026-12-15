"""Independent LP and nested-grid checks for the finite-pose certificate."""

import csv
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

from certify import breakdown


def verify_programs():
    rng = np.random.default_rng(2026)
    worst = 0
    for trial in range(200):
        mass = rng.dirichlet(np.ones(11))
        differences = rng.normal(0.3, 1, (7, 11))
        _, witness, _ = breakdown(mass, differences)
        radii = []
        for gap in differences:
            result = linprog(
                np.ones(len(mass)), A_ub=[-gap], b_ub=[-gap @ mass],
                bounds=list(zip(np.zeros(len(mass)), mass)), method="highs"
            )
            assert result.success
            radii.append(result.fun)
            _, individual, _ = breakdown(mass, gap[None, :])
            worst = max(worst, abs(result.fun - sum(individual)))
        worst = max(worst, abs(min(radii) - sum(witness)))
    assert worst < 1e-8
    print("1,400 independent LPs; maximum discrepancy:", worst)


def verify_small_gaps():
    # A feasibility tolerance alone cannot resolve a tiny residual when
    # the marginal score can also be tiny.
    cases = [
        ([0.5, 0.5], [0.01, 1e-14], 1.0),
        ([0.5, 0.5], [0.01, 0.0], 0.5),
        ([0.5, 0.25, 0.25], [0.01, 1e-14, -5e-15], 0.625),
        ([0.5, 0.5], [1.0, -1.0], 0.0),
        ([0.3, 0.7], [0.0, 0.0], 0.0),
    ]
    for weights, terms, expected in cases:
        for scale in [1e-15, 1, 1e8]:
            _, witness, _ = breakdown(np.array(weights), np.array([terms]) * scale)
            assert abs(sum(witness) - expected) < 1e-12
    print("15 scale and tie regressions passed")


def load(path):
    with path.open() as handle:
        return {(r["reference"], r["moving"], r["method"]): float(r["erased_mass"])
                for r in csv.DictReader(handle)}


def verify_grids():
    root = Path(__file__).resolve().parents[1]
    coarse = load(root / "certificates.csv")
    dense = load(root / "certificates-dense.csv")
    assert len(coarse) == 96 and coarse.keys() == dense.keys()
    assert all(-1e-12 <= dense[key] <= coarse[key] + 1e-10 for key in dense)
    assert all(value <= 1 + 1e-10 for value in coarse.values())
    for label, grid in [("coarse", coarse), ("dense", dense)]:
        paired = [(grid[left, right, "molecular"], grid[left, right, "shape"])
                  for left, right, method in grid if method == "shape"]
        print(label, "molecular and shape medians:", np.median(paired, axis=0))
        print("larger molecular radius:", sum(a > b for a, b in paired), "of", len(paired))


if __name__ == "__main__":
    verify_small_gaps()
    verify_programs()
    verify_grids()
