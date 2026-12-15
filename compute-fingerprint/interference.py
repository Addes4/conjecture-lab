"""Can two-source interference predict the error at four or eight sources?"""

import numpy as np

from experiment import OUTPUT, write_result


def relative_rms(size, dimension):
    """Independent centered source vectors with common covariance, positive trace."""
    return np.sqrt(2 * (1 - 1 / size) / dimension)


def measured(direct, shortcut):
    # Each array is [bank, size, focal recording, 200 ms interval, scale].
    residual = direct.astype(float) - shortcut
    rms = np.sqrt(np.mean(residual**2, axis=(2, 3)))
    expected = shortcut.mean(axis=(2, 3), dtype=float)
    return rms / expected


def compare(actual, predicted):
    error = np.abs(np.log(predicted / actual))
    return {
        "median_factor": float(np.exp(np.median(error))),
        "mean_absolute_log_error": float(error.mean()),
        "median_per_scale": np.exp(np.median(error, axis=0)).tolist(),
        "per_bank": error.mean(axis=1).tolist(),
    }


def predict(error, white_rank, independent):
    pair_rms = error[:, 1]
    if independent:
        # In the replication set, calibrate with the other disjoint bank of ten.
        pair_rms = pair_rms.reshape(-1, 2, 5)[:, ::-1].reshape(-1, 5)
    dimension = 1 / pair_rms**2
    results = {"median_rank": np.median(dimension, axis=0).tolist(),
               "white_rank": white_rank, "independent_banks": independent}
    for position, size in ((2, 4), (3, 8)):
        actual = error[:, position]
        predicted = relative_rms(size, dimension)
        white = np.broadcast_to(relative_rms(size, np.array(white_rank)), predicted.shape)
        results[size] = {
            "observed": np.median(actual, axis=0).tolist(),
            "predicted": np.median(predicted, axis=0).tolist(),
            "rank": compare(actual, predicted), "flat": compare(actual, pair_rms),
            "white": compare(actual, white),
        }
    return results


def run():
    direct, shortcut = [], []
    for path in sorted((OUTPUT / "mixtures").glob("*.npz")):
        with np.load(path, allow_pickle=False) as archive:
            # Inference-only mixtures hold the source distribution fixed.
            direct.append(archive["direct"][:, 0])
            shortcut.append(archive["shortcut"][:, 0])
    original = measured(np.stack(direct), np.stack(shortcut))
    with np.load(OUTPUT / "replication.npz", allow_pickle=False) as data:
        traces = {}
        for name in ("direct", "shortcut"):
            values = data[name][:, :, 0]
            traces[name] = values.reshape(10, 4, 10, 25, 5, 5).mean(axis=-2, dtype=float)
    external = measured(traces["direct"], traces["shortcut"])
    results = {
        "original": predict(original, [1937500, 12500, 2500, 500, 120], False),
        "replication": predict(external, [15625, 12500, 2500, 500, 120], True),
    }
    for source, metrics in results.items():
        print(source, "median effective dimensions", np.round(metrics["median_rank"], 1))
        for size in (4, 8):
            row = metrics[size]
            print(size, "observed", np.round(row["observed"], 4), "forecast", np.round(row["predicted"], 4))
            for kind in ("rank", "flat", "white"):
                print(kind, "median factor", round(row[kind]["median_factor"], 3),
                      "mean |log error|", round(row[kind]["mean_absolute_log_error"], 4))
    write_result("interference.json", results)


if __name__ == "__main__":
    run()
