"""Leave-source-lineage-out evaluation for measured-trace superposition."""

import numpy as np

from aggregate import CONDITIONS, SIZES
from corpus import lineage
from experiment import OUTPUT, counts, write_result
from meter_study import holdout, meter_features


def summarize_panels(values, models):
    groups = np.repeat([lineage(name) for name in models], len(CONDITIONS) * 10)
    truth = np.tile(np.repeat([0, 1, 1], 10), len(models))
    tasks = np.where(truth == 1, "training", "inference")
    scores = holdout(meter_features(values.reshape(-1, 25, 5)), truth, groups, tasks)
    result = counts(truth, scores >= 0.5)
    votes = scores.reshape(len(models), len(CONDITIONS), 10)
    difference = votes[:, 1:, :] - votes[:, :1, :]
    result["paired"] = float(np.mean((difference > 0) + 0.5 * (difference == 0)))
    # Exploratory: replace the matched negative with a different panel of this model.
    all_pairs = votes[:, 1:, :, None] - votes[:, :1, None, :]
    other = all_pairs[:, :, ~np.eye(10, dtype=bool)]
    result["other_panel"] = float(np.mean((other > 0) + 0.5 * (other == 0)))
    result["full"] = int((votes[:, 1] >= 0.5).sum())
    result["lora"] = int((votes[:, 2] >= 0.5).sum())
    result["per_lineage"] = {}
    for name in np.unique(groups):
        select = groups == name
        result["per_lineage"][name] = counts(truth[select], scores[select] >= 0.5)
    return result


def study():
    models, direct, shortcut = [], [], []
    for path in sorted((OUTPUT / "mixtures").glob("*.npz")):
        with np.load(path, allow_pickle=False) as archive:
            models.append(str(archive["model"]))
            direct.append(archive["direct"])
            shortcut.append(archive["shortcut"])
    if len(set(models)) != 17 or len(models) != 17:
        raise ValueError("Expected one panel per source model")
    np.testing.assert_allclose(np.array(direct)[:, 0], np.array(shortcut)[:, 0], rtol=1e-6)
    result = {}
    for method, recordings in (("direct", direct), ("shortcut", shortcut)):
        result[method] = {}
        for index, size in enumerate(SIZES):
            stats = summarize_panels(np.array(recordings)[:, index], models)
            result[method][size] = stats
            print(method, size, {key: value for key, value in stats.items() if key != "per_lineage"})
    write_result("mixture.json", result)


if __name__ == "__main__":
    study()
