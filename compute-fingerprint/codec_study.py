"""Compare compressed temporal detail against float32 at the same byte budget."""

import numpy as np

from codec import round_trip
from experiment import OUTPUT, write_result
from meter_study import meter_features
from probe import packets
from sensitivity import evaluate


def study():
    with np.load(OUTPUT / "h200.npz", allow_pickle=False) as data:
        corpus = dict(data)
    values = packets(corpus["frames"], "scales", 25)
    decoded = round_trip(values)
    error = abs(decoded - values) / np.maximum(values, 1e-20)
    results = {"relative_error": np.percentile(error, [50, 95, 99]).tolist(), "prefixes": []}
    for seconds in range(1, 6):
        features = meter_features(decoded[:, :seconds * 25])
        row = evaluate(corpus, features)
        results["prefixes"].append(row)
        print(seconds, row["balanced"], row["detected"], row["false"], row["worst"],
              row["stress_detected"], row["controls_called_training"])
    print("Relative error p50/95/99:", results["relative_error"])
    write_result("codec.json", results)


if __name__ == "__main__":
    study()
