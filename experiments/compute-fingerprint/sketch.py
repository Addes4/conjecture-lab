"""How should a distributed meter spend a fixed number of linear projections?"""

import itertools

import numpy as np

from experiment import OUTPUT, write_result


def shrinkage(error, noise, counts):
    return error * counts / (error * counts + noise)


def allocation(error, noise, budget):
    """Exact separable integer optimum by diminishing marginal gains."""
    counts = np.zeros(len(error), dtype=int)
    for _ in range(budget):
        current = error * counts + noise
        reductions = error**2 * noise / (current * (current + error))
        counts[np.argmax(reductions)] += 1
    return counts


def risk(error, noise, counts, weight):
    if ((counts == 0) & (weight != 0)).any():
        raise ValueError("Cannot weight unobserved projections")
    return (1 - weight)**2 * error + weight**2 * noise / np.maximum(counts, 1)


def calibrate(direct, shortcut, n):
    # Calibrate with one- and two-source recordings only.
    single = direct[0]
    mean = single.mean(axis=(0, 1))
    kappa = (single**2).mean(axis=(0, 1)) / mean**2
    delta = direct[1] - shortcut[1]
    squared_rms = (delta**2).mean(axis=(0, 1)) / shortcut[1].mean(axis=(0, 1))**2
    error = 2 * (1 - 1 / n) * squared_rms
    noise = 2 * (1 + (kappa - 1) / n + error)
    return error, noise


def evaluate(direct, shortcut, n, budget):
    size = {4: 2, 8: 3}[n]
    observed = []
    for test in range(len(direct)):
        train = test + 1 if test % 2 == 0 else test - 1
        error, noise = calibrate(direct[train], shortcut[train], n)
        target = direct[test, size]
        local = shortcut[test, size]
        normalizer = local.mean(axis=(0, 1))**2
        actual_error = np.square(target - local).mean(axis=(0, 1)) / normalizer
        actual_noise = 2 * np.square(target).mean(axis=(0, 1)) / normalizer
        counts = allocation(error, noise, budget)
        equal = np.full(5, budget // 5)
        weight = shrinkage(error, noise, counts)
        uniform_weight = shrinkage(error, noise, equal)
        best = allocation(actual_error, actual_noise, budget)
        best_weight = shrinkage(actual_error, actual_noise, best)
        observed.append({
            "counts": counts.tolist(), "weight": weight.tolist(),
            "shortcut": float(actual_error.sum()),
            "sketch_only": float(np.sum(actual_noise / equal)),
            "uniform": float(risk(actual_error, actual_noise, equal, uniform_weight).sum()),
            "allocated": float(risk(actual_error, actual_noise, counts, weight).sum()),
            "oracle": float(risk(actual_error, actual_noise, best, best_weight).sum()),
        })
    result = {"banks": observed}
    for method in ("shortcut", "sketch_only", "uniform", "allocated", "oracle"):
        result[method] = float(np.mean([item[method] for item in observed]))
    result["average_counts"] = np.mean([item["counts"] for item in observed], axis=0).tolist()
    result["wins"] = sum(row["allocated"] < row["uniform"] for row in observed)
    return result


def study():
    with np.load(OUTPUT / "replication.npz", allow_pickle=False) as archive:
        data = {key: archive[key][:, :, 0].reshape(10, 4, 10, 25, 5, 5).mean(axis=-2, dtype=float)
                for key in ("direct", "shortcut")}
    results = {}
    for n, budget in itertools.product((4, 8), (5, 25, 100)):
        row = evaluate(data["direct"], data["shortcut"], n, budget)
        results[f"{n}-{budget}"] = row
        print(n, budget, "mean projection counts:", row["average_counts"], "wins", row["wins"])
        print("MSE / shortcut", {name: round(row[name] / row["shortcut"], 4)
                                 for name in ("sketch_only", "uniform", "allocated", "oracle")})
    write_result("sketch.json", results)


if __name__ == "__main__":
    study()
