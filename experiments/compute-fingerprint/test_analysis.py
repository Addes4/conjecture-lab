"""Deterministic checks of the experiment protocol, independent of host load."""

import json
import tempfile
import unittest
from pathlib import Path

import numpy as np

from analysis import coarsen, load, report, signals, split
from models import METHODS, UNKNOWN, fit, trajectory


def fixture():
    runs = []
    rng = np.random.default_rng(42)
    for family in ("MLP", "GRU"):
        for task, center in (("training", 70), ("batch", 30), ("mixed", 100)):
            values = rng.normal(center, 1, size=128)
            samples = [{"ms": 100 * (i + 1), "user": float(value)}
                       for i, value in enumerate(values)]
            runs.append({
                "id": str(len(runs)), "family": family, "task": task, "seed": 1,
                "hardware": {"device": "cpu"}, "interval_ms": 100, "batch": 16,
                "samples": samples,
            })
    return runs


class StudyTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / "test.jsonl"
        self.runs = fixture()
        self.write()

    def write(self):
        self.path.write_text("".join(json.dumps(run) + "\n" for run in self.runs))

    def test_family_and_controls_excluded_before_fitting(self):
        train, test = split(load(self.path), "MLP")
        self.assertEqual({run["family"] for run in train}, {"GRU"})
        self.assertEqual({run["family"] for run in test}, {"MLP"})
        self.assertNotIn("Control", {run["truth"] for run in train})
        before = report(self.path)
        # Changing a neighboring held-out run must not change the fitted scaler/model.
        for sample in self.runs[1]["samples"]:
            sample["user"] *= 3
        self.write()
        after = report(self.path)
        for original, changed in zip(before["levels"], after["levels"]):
            self.assertEqual(original["data"]["0"], changed["data"]["0"])

    def test_end_to_end_counts_and_rejection(self):
        result = report(self.path)
        json.dumps(result, allow_nan=False)
        for level in result["levels"]:
            self.assertEqual(level["count"] * level["interval"], 12800)
            metrics = level["metrics"]["AR(1)"][level["count"]]
            self.assertEqual(metrics["correct"], 4)
            self.assertEqual(metrics["rejected"], 2)
            self.assertNotIn("familiar", metrics)
            for method in METHODS:
                stats = level["metrics"][method]["first"]
                total = sum(stats[key] for key in ("correct", "misses", "false_alarms", "abstained"))
                self.assertEqual(total, 4)

    def test_familiar_reference_holds_out_the_seed(self):
        # Invert both labels on the second seed. A seed-holdout must get them wrong.
        for run in fixture():
            if run["task"] == "mixed":
                continue
            run["id"] = "other-" + run["id"]
            run["seed"] = 2
            run["task"] = "training" if run["task"] == "batch" else "batch"
            self.runs.append(run)
        self.write()
        level = report(self.path)["levels"][0]
        reference = level["metrics"]["AR(1)"][level["count"]]["familiar"]
        self.assertEqual(reference["misses"], 4)
        self.assertEqual(reference["false_alarms"], 4)

    def test_mismatched_device_and_missing_observations_rejected(self):
        self.runs[0]["hardware"]["device"] = "cuda"
        self.write()
        with self.assertRaisesRegex(ValueError, "separate study"):
            load(self.path)
        self.runs[0]["hardware"]["device"] = "cpu"
        self.runs[0]["samples"][3]["ms"] += 100
        self.write()
        with self.assertRaisesRegex(ValueError, "Irregular sampling"):
            load(self.path)

    def test_frequency_axis_and_block_means(self):
        series = np.array([[1], [3], [10], [14]])
        np.testing.assert_array_equal(coarsen(series, 2), [[2], [12]])
        wave = 30 + 6 * np.sin(2 * np.pi * np.arange(128) / 8)
        run = {"samples": [{"power": value} for value in wave]}
        trace = signals(run, ["power"], 1, 100)
        amplitudes = trace["frequency"]["power"]
        self.assertAlmostEqual(trace["hz"][np.argmax(amplitudes)], 1.25)
        self.assertAlmostEqual(max(amplitudes), 6, places=2)


class ModelTests(unittest.TestCase):
    def test_prefix_is_causal_and_explainable(self):
        rng = np.random.default_rng(11)
        target = rng.normal(size=(64, 2))
        for method in METHODS:
            models = {
                "Training": fit([rng.normal(0, 1, (64, 2))], method),
                "Inference": fit([rng.normal(1, 2, (64, 2))], method),
            }
            prefix = trajectory(target[:16], models, method)
            full = trajectory(target, models, method)
            self.assertEqual(prefix, full[:len(prefix)])
            for point in full:
                self.assertAlmostEqual(sum(point["parts"]), point["llr"])
                if point["n"] < 8:
                    self.assertEqual(point["decision"], UNKNOWN)

    def test_autocorrelation_changes_the_likelihood(self):
        # Identical marginals, opposite lag dependence.
        alternating = np.tile([-1.0, 1.0], 64)[:, None]
        persistent = np.sort(alternating, axis=0)
        models = {
            "Training": fit([alternating], "AR(1)"),
            "Inference": fit([persistent], "AR(1)"),
        }
        points = trajectory(alternating, models, "AR(1)")
        self.assertEqual(points[0]["llr"], 0)
        self.assertEqual(points[-1]["decision"], "Training")
        self.assertEqual(trajectory(persistent, models, "AR(1)")[-1]["decision"], "Inference")

    def test_identical_hypotheses_abstain(self):
        samples = np.ones((32, 2))
        for method in METHODS:
            model = fit([samples], method)
            points = trajectory(samples, {"Training": model, "Inference": model}, method)
            self.assertEqual(points[-1]["decision"], UNKNOWN)


if __name__ == "__main__":
    unittest.main()
