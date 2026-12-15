"""Small counterexamples for the timing, sign, competing-risk and policy assumptions."""

import math
import unittest

import numpy as np

from control import choose, qualifies
from forecast import block_interval
from maker_extract import yes_coordinates
from maker_models import History, hawkes_terms, incidence, ridge
from maker_panel import ahead, filter_step, period, race, signal_path
from markouts import markout
from windows import latest


class ObservationTests(unittest.TestCase):
    def test_taker_selling_no_is_equivalent_to_buying_yes(self):
        market = {"tokens": ["511", "512"]}
        self.assertEqual(yes_coordinates(market, "200", "SELL", 2200),
                         yes_coordinates(market, "1ff", "BUY", 7800))
        self.assertEqual(yes_coordinates(market, "200", "BUY", 2200), (-1, 7800))

    def test_signed_markout(self):
        self.assertAlmostEqual(markout(1, .42, .40), 2)
        self.assertAlmostEqual(markout(-1, .42, .40), -2)
        self.assertAlmostEqual(markout(1, .42, .44), -2)

    def test_receipt_not_venue_clock(self):
        quotes = [[1, 920, 4100, 4200, 20], [3, 1400, 4500, 4600, 900]]
        self.assertEqual(latest(quotes, 2)[:2], [4100, 4200])
        self.assertEqual(latest(quotes, 3)[:2], [4500, 4600])

    def test_never_reuse_a_queue_at_the_wrong_price_or_age(self):
        levels = [[5, 4900, 4000, 123000000]]
        self.assertEqual(ahead(levels, 6, 4000), 123)
        self.assertIsNone(ahead(levels, 4, 4000))
        self.assertIsNone(ahead(levels, 6, 4100))
        self.assertIsNone(ahead(levels, 15, 4000))

    def test_replacement_censors_subsequent_print(self):
        book = [[10, 10000, 2000, 3000, 0], [12, 12000, 2100, 3000, 0]]
        trades = [[11000, 0, 1, 3000, 1], [12001, 0, -1, 2000, 1]]
        result = race(book, trades, 10, 1, 2000)
        self.assertEqual((result["time"], result["cause"]), (2, "replace"))
        self.assertFalse(result["prints"])

    def test_touch_at_same_update_is_flagged(self):
        book = [[10, 10000, 2000, 3000, 0], [12, 12000, 2000, 3100, 0]]
        result = race(book, [[11900, 0, 1, 3100, 12000000]], 10, -1, 3000)
        result["ahead"] = 0
        self.assertEqual(result["cause"], "touch")
        self.assertTrue(result["ambiguous"])
        self.assertTrue(qualifies(result, "front"))
        self.assertFalse(qualifies(result, "strict"))

    def test_fractional_queue_units(self):
        opportunity = {"ahead": 30.5, "prints": [[2000, 3000, 26000000, 0]]}
        self.assertTrue(qualifies(opportunity, "half_queue"))
        self.assertFalse(qualifies(opportunity, "back_queue"))
        opportunity["prints"].append([3000, 3000, 14500000, 0])
        self.assertTrue(qualifies(opportunity, "back_queue"))
        opportunity["ahead"] = None
        self.assertFalse(qualifies(opportunity, "known_front"))

    def test_first_second_trade_invalidates_delayed_submission(self):
        sample = {"ahead": 0, "prints": [[100, 3000, 1000, 0], [1500, 3000, 22000000, 0]]}
        self.assertTrue(qualifies(sample, "front"))
        self.assertFalse(qualifies(sample, "front_1s"))


class ModelTests(unittest.TestCase):
    def test_kalman_no_future_or_repeated_identical_update(self):
        quotes = [[112, 112000, 4000, 4400, 0], [114, 114000, 4000, 4400, 0]]
        spot = [100] * 3601
        first = signal_path(quotes, quotes, quotes, spot, 95, 105, 7200, .03)
        changed = quotes + [[117, 117000, 8000, 9000, 0]]
        second = signal_path(changed, quotes, quotes, spot, 95, 105, 7200, .03)
        self.assertEqual(first[116], second[116])
        self.assertEqual(first[112][6], first[114][6])
        self.assertNotEqual(first[117], second[117])
        self.assertGreater(filter_step(.1, .01, .7, .02)[0], filter_step(.1, .01, .7, .2)[0])

    def test_hawkes_exposure_and_history_causality(self):
        panel = {"symbol": "BTC", "messages": [[2000, 1], [4000, -1]]}
        groups, exposure, area = hawkes_terms([panel], .5)
        np.testing.assert_allclose(groups[0], [0, .5 * math.exp(-1)])
        self.assertAlmostEqual(area, 2)
        self.assertEqual(exposure[0], 3600)
        flow = {"seconds": 2, "mu": {"BTC": .01}, "eta": .25}
        state = History(panel, flow)
        # With no history the conditional rate equals its baseline, not zero.
        self.assertEqual(state.state(1, 1), [math.log1p(1), 0, 0])
        self.assertGreater(state.state(3, 1)[1], 0)
        self.assertLess(state.state(4, 1)[1], 0)

    def test_competing_risk_incidence(self):
        value = incidence(.1, .2, 10)
        self.assertAlmostEqual(value, (1 - math.exp(-3)) / 3)
        self.assertLess(value, incidence(.1, 0, 10))

    def test_cutoff_and_holdout_do_not_leak_into_training(self):
        self.assertEqual([period(x) for x in ("2026-11-03", "2026-11-04", "2026-11-14")],
                         ["train", "validation", "test"])
        features = np.array([[1, 1], [1, 2], [1, 3], [1, 100]], float)
        target = np.array([-1, 1, 2, 8], float)
        train = np.array([True, True, False, False])
        original = ridge(features, target, train)
        target[2:] = -100
        features[-1] = 10000
        np.testing.assert_allclose(original[:3], ridge(features, target, train)[:3])
        self.assertIsNone(block_interval([1, 2, 3]))

    def test_bellman_obeys_hard_cap_even_for_valuable_bid(self):
        values = {i: 0 for i in range(-2, 3)}
        action, reward = choose(2, (.9, 10), (.4, .5), values)
        self.assertEqual(action, (0, 1))
        self.assertAlmostEqual(reward, .2)

    def test_risk_can_favor_unwinding_an_unprofitable_quote(self):
        values = {i: -i ** 2 for i in range(-2, 3)}
        action, reward = choose(1, (.5, .1), (.5, -.2), values)
        self.assertEqual(action, (0, 1))
        self.assertAlmostEqual(reward, -.6)


if __name__ == "__main__":
    unittest.main()
