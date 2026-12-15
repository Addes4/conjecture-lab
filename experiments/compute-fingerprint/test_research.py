"""Protocol tests. No cloud credentials, GPU, downloads or live sensors needed."""

import itertools
import unittest

import numpy as np

from aggregate import background_plan
from codec import decode, encode, round_trip
from fleet import assignment, plan, sample
from probe import packets

try:
    from corpus import lineage
    from meter_study import first_call, rank_paths
    from transfer import folds, validation_runs
    from transport import normalize_against_other_bank
    from invariant import log_contrast
    from machine import repeats
    from panel_audit import donor_sets
    from fleet_study import enroll
    from interference import relative_rms
    from geometry import project
    from sketch import allocation, risk, shrinkage
except ModuleNotFoundError as error:
    if error.name != "sklearn":
        raise
    folds = None


class MeterTests(unittest.TestCase):
    def test_four_card_reduction_keeps_aggregate_only(self):
        from types import SimpleNamespace

        sensors = SimpleNamespace(
            NVML_CLOCK_SM="sm",
            nvmlDeviceGetPowerUsage=lambda card: card * 1000,
            nvmlDeviceGetClockInfo=lambda card, _: card * 100,
            nvmlDeviceGetUtilizationRates=lambda card: SimpleNamespace(gpu=card * 10, memory=card),
        )
        observed = sample(sensors, [1, 1, 3, 3])
        self.assertGreaterEqual(observed.pop("query_ms"), 0)
        self.assertEqual(observed, {"watts": 8, "clock": 200, "memory": 2, "busy": 20, "spread": 10})

    def test_four_board_controls_retain_three_matched_peers(self):
        for seed, family, batch, mode, slot in plan("L4"):
            jobs = [assignment(mode, slot, card, batch) for card in range(4)]
            normal = jobs.count(("batch", batch))
            expected = {"inference": 4, "one": 3, "all": 0, "different_batch": 3}
            self.assertEqual(normal, expected[mode])
            if mode == "different_batch":
                self.assertTrue(all(task == "batch" for task, _ in jobs))
                self.assertEqual({size for _, size in jobs}, {16, 128})

    def test_fixed_packet_size_and_independent_seconds(self):
        values = np.exp2(np.random.default_rng(21).uniform(-4, 8, (3, 25, 5)))
        values[:, :, 3] = 2
        stream = encode(values)
        self.assertEqual(stream.nbytes, 300)
        np.testing.assert_array_equal(decode(stream)[..., 3], 2)
        np.testing.assert_allclose(round_trip(values), values, rtol=0.15)
        values[1:] *= 200
        np.testing.assert_array_equal(encode(values)[0], stream[0])
        with self.assertRaises(ValueError):
            decode(stream[:, :-1])

    def test_matched_payload_and_energy_identity(self):
        frames = np.zeros((3, 125, 9), dtype=np.float32)
        frames[:, :, 0] = np.arange(125)
        frames[:, :, 1:] = np.arange(1, 9)
        scales = packets(frames, "scales", 5)
        rms = packets(frames, "rms", 25)
        self.assertEqual(scales.nbytes, rms.nbytes)
        np.testing.assert_allclose(scales.sum(axis=2), 36)
        squared = np.square(packets(frames, "rms", 1))
        expected = np.square(rms).reshape(3, 5, 25, 1).mean(axis=2)
        np.testing.assert_allclose(squared, expected, rtol=1e-6)

    def test_stored_raw_hashes_are_unique(self):
        with np.load("research/h200.npz", allow_pickle=False) as data:
            self.assertEqual(data["frames"].shape, (1610, 125, 9))
            self.assertEqual(len(set(data["sha256"])), 1610)
            self.assertTrue(np.isfinite(data["frames"]).all())

    def test_donors_are_unique_and_exclude_the_focal_trace(self):
        for index in range(10):
            donors = [donor for donor, _ in background_plan(731, index)]
            self.assertEqual(sorted(donors), [i for i in range(10) if i != index])


@unittest.skipIf(folds is None, "Install the research dependency group")
class ResearchTests(unittest.TestCase):
    def test_projection_allocation_matches_integer_search(self):
        error = np.array([0.08, 0.18, 0.11])
        noise = np.array([1.0, 2.0, 1.0])
        for budget in range(1, 9):
            candidates = [np.array(items) for items in itertools.product(range(budget + 1), repeat=3)
                          if sum(items) == budget]
            losses = [risk(error, noise, counts, shrinkage(error, noise, counts)).sum()
                      for counts in candidates]
            chosen = allocation(error, noise, budget)
            weight = shrinkage(error, noise, chosen)
            self.assertAlmostEqual(risk(error, noise, chosen, weight).sum(), min(losses))

    def test_projection_noise_on_a_fixed_signal(self):
        rng = np.random.default_rng(731)
        vector = np.array([1.0, 0.0, 2.0])
        observations = rng.normal(size=(25000, 8, 3)) @ vector
        estimates = np.square(observations).mean(axis=1)
        self.assertAlmostEqual(estimates.mean(), 5.0, delta=0.06)
        self.assertAlmostEqual(estimates.var(), 2 * 5**2 / 8, delta=0.25)

    def test_inference_line_accepts_all_linear_mixtures(self):
        first = np.array([15.0, 4.0])
        second = np.array([85.0, 30.0])
        for fraction in (0, 0.25, 0.5, 0.75, 1):
            point = first + fraction * (second - first)
            result = project(point, first, second)
            self.assertAlmostEqual(result["distance"], 0)
            self.assertAlmostEqual(result["fraction"], fraction)

    def test_independent_non_gaussian_sources_obey_rank_law(self):
        # Enumerate the entire distribution of four independent two-mode sources.
        draws = np.array(list(itertools.product((-1, 1), repeat=8))).reshape(-1, 4, 2)
        draws = draws * np.array([1, 2])
        direct = np.square(draws.mean(axis=1)).sum(axis=1)
        shortcut = np.square(draws).sum(axis=(1, 2)) / 16
        error = np.sqrt(np.mean((direct - shortcut)**2)) / shortcut.mean()
        self.assertAlmostEqual(error, relative_rms(4, (1 + 4)**2 / (1 + 16)))
        self.assertAlmostEqual(np.mean(direct - shortcut), 0)

    def test_coherence_breaks_rank_law(self):
        # If all eight signals are identical, the normalized discrepancy is seven.
        copies = np.tile(np.array([1, -3, 2]), (8, 1))
        direct = np.square(copies.mean(axis=0)).sum()
        shortcut = np.square(copies).sum() / 64
        self.assertEqual((direct - shortcut) / shortcut, 7)
        self.assertLess(relative_rms(8, 1), 7)

    def test_sensor_repeat_features_remove_levels(self):
        values = np.array([[[1, 0], [1, 4], [3, 4], [3, 6]]])
        np.testing.assert_allclose(repeats(values), [[2/3, 1/3]])
        np.testing.assert_array_equal(repeats(values), repeats(100 - 20 * values))

    def test_gain_invariance(self):
        raw = np.random.default_rng(731).uniform(0.1, 25, (8, 125, 5))
        gains = np.linspace(0.5, 2.5, 8).reshape(-1, 1, 1)
        np.testing.assert_allclose(log_contrast(raw), log_contrast(raw * gains**2), atol=1e-12)

    def test_disjoint_match_availability(self):
        for size, expected in ((1, 170), (2, 170), (4, 99), (8, 0)):
            eligible = 0
            for seed in range(731, 748):
                panels = donor_sets(seed, size)
                eligible += sum(any(focal.isdisjoint(other) for other in panels) for focal in panels)
            self.assertEqual(eligible, expected)

    def test_fleet_reference_does_not_include_test_seed_or_alternate_batch(self):
        metadata = [("board", *trial) for trial in plan("board")]
        names = ("sku", "seed", "family", "batch", "mode", "slot")
        rows = {name: np.array(column) for name, column in zip(names, zip(*metadata))}
        values = np.zeros((len(metadata), 1))
        values[(rows["seed"] == 201) | (rows["mode"] == "different_batch")] = 1
        centered = enroll(rows, values)
        np.testing.assert_array_equal(centered[rows["seed"] == 201], 1)

    def test_enrollment_uses_only_other_bank_inference(self):
        features = np.zeros((5, 2, 2, 10, 3))
        features[:, 0, 0] = 20
        features[:, 1, 0] = 60
        features[:, :, 1] = 100
        output = normalize_against_other_bank(features)
        np.testing.assert_array_equal(output[:, 0, 1], 40)
        np.testing.assert_array_equal(output[:, 1, 1], 80)
        features[:, 0, 0] += 5
        new = normalize_against_other_bank(features)
        np.testing.assert_array_equal(output[:, 0, 1], new[:, 0, 1])

    def test_related_models_stay_together(self):
        self.assertEqual(lineage("qwen4b"), lineage("qwen14b"))
        self.assertEqual(lineage("mistral7b"), lineage("nemo12b"))

    def test_stopping_respects_ties_future_and_rank_resolution(self):
        groups = np.repeat(np.arange(10), 2)
        truth = np.tile([0, 1], 10)
        scores = np.repeat(np.where(truth == 1, 0.8, 0.2)[:, None], 5, axis=1)
        scores[0, 1:] = 0.95
        paths = rank_paths(scores, truth, groups, 0)
        self.assertEqual(paths[0, 0, 0], 1.0)
        self.assertEqual(paths[0, 1, 0], 0.1)
        self.assertTrue((np.diff(paths, axis=1) <= 0).all())
        self.assertTrue((first_call(paths > 0.05)[0] == -1).all())
        # One extreme late reading in a calibration family counts at every test look.
        scores[2, -1] = 0.99
        self.assertEqual(rank_paths(scores, truth, groups, 0)[0, 1, 0], 0.2)

    def test_first_singleton_and_empty_sets(self):
        allowed = np.array([[[1, 1], [1, 0], [0, 0]], [[1, 1], [0, 0], [0, 0]]])
        prediction, when = first_call(allowed)
        np.testing.assert_array_equal(prediction, [0, -1])
        np.testing.assert_array_equal(when, [2, 0])

    def test_joint_holdout_excludes_union(self):
        pairs = list(itertools.product(("a", "b", "c"), ("x", "y", "z")))
        rows = {"sku": np.array([pair[0] for pair in pairs]),
                "family": np.array([pair[1] for pair in pairs])}
        tests = np.zeros(len(pairs))
        for train, test in folds(rows, "both"):
            tests += test
            self.assertEqual(train.sum(), 4)
            for values in rows.values():
                self.assertFalse(set(values[train]) & set(values[test]))
        np.testing.assert_array_equal(tests, np.ones(len(pairs)))

    def test_balanced_validation_campaign(self):
        runs = validation_runs()
        self.assertEqual(len(runs), 378)
        self.assertEqual(len({run["session"] for run in runs}), 9)
        matched = [run for run in runs if run["task"] in ("training", "batch")]
        keys = [(run["sku"], run["family"], run["seed"], run["batch"]) for run in matched]
        self.assertEqual(len(set(keys)), 72)
        self.assertTrue(all(keys.count(key) == 2 for key in keys))


if __name__ == "__main__":
    unittest.main()
