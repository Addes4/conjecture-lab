"""Causal features, exponential Hawkes likelihood and regularized regressions."""

from bisect import bisect_right
from collections import defaultdict
from math import exp, log1p

import numpy as np
from scipy.optimize import minimize

from catalog import ASSETS
from maker_panel import period


SYMBOLS = list(ASSETS)
OWN = ["constant", "buy", "price", "width", "uncertainty", "age", "elapsed",
       "ETH", "SOL", "XRP", "spot5", "spot60"]
GAP = ["gap", "outside", "proxy_width", "proxy_age"]
FILTER = ["filtered_gap", "filter_uncertainty"]
FLOW = ["intensity", "imbalance", "count"]
MODELS = {
    "own": OWN, "raw": OWN + GAP, "filtered": OWN + FILTER,
    "flow": OWN + FLOW, "full": OWN + GAP + FILTER + FLOW,
}
FIELDS = MODELS["full"]


def times(panel):
    return [(ms / 1000, side) for ms, side in panel["messages"] if ms < 3600000]


def hawkes_terms(panels, decay):
    """Sufficient terms for λ(t) = μ_asset + η β Σ exp(−β(t−t_i))."""
    groups = defaultdict(list)
    exposure = np.zeros(len(SYMBOLS))
    mass = 0
    for panel in panels:
        asset = SYMBOLS.index(panel["symbol"])
        exposure[asset] += 3600
        previous = 0
        excitation = 0
        for stamp, side in times(panel):
            excitation *= exp(-decay * (stamp - previous))
            groups[asset].append(excitation)
            excitation += decay
            mass += 1 - exp(-decay * (3600 - stamp))
            previous = stamp
    return {key: np.array(values) for key, values in groups.items()}, exposure, mass


def hawkes_loss(values, terms):
    groups, exposure, mass = terms
    rates = np.exp(values[:-1])
    eta = values[-1]
    loss = rates @ exposure + eta * mass
    for asset, events in groups.items():
        loss -= np.log(rates[asset] + eta * events).sum()
    return float(loss)


def fit_flow(panels):
    splits = {split: [p for p in panels if period(p["day"]) == split]
              for split in ("train", "validation", "test")}
    fitted = []
    for seconds in [1, 5, 30, 120]:
        decay = 1 / seconds
        groups, exposure, mass = hawkes_terms(splits["train"], decay)
        rates = [len(groups.get(index, [])) / total for index, total in enumerate(exposure)]
        base = np.log(np.maximum(rates, 1e-9))
        result = minimize(hawkes_loss, np.append(base, .25),
                          args=((groups, exposure, mass),), method="L-BFGS-B",
                          bounds=[(-22, 0)] * len(SYMBOLS) + [(0, .995)])
        if not result.success:
            raise ArithmeticError(result.message)
        validation = hawkes_terms(splits["validation"], decay)
        fitted.append((hawkes_loss(result.x, validation), seconds, result.x))
    loss, seconds, params = min(fitted, key=lambda row: row[0])
    test = hawkes_terms(splits["test"], 1 / seconds)
    count = sum(len(events) for events in test[0].values())
    poisson = hawkes_loss(np.append(base, 0), test)
    fitted_loss = hawkes_loss(params, test)
    return {
        "seconds": seconds, "eta": float(params[-1]),
        "mu": dict(zip(SYMBOLS, np.exp(params[:-1]).tolist())),
        "test_events": count, "gain_nats_per_event": (poisson - fitted_loss) / count,
        "validation_nll": {duration: nll for nll, duration, values in fitted},
    }


class History:
    """Use only prints available by the decision. Do not backfill delayed messages."""

    def __init__(self, panel, flow):
        self.mu = flow["mu"][panel["symbol"]]
        self.coefficient = flow["eta"] / flow["seconds"]
        self.duration = flow["seconds"]
        self.events = times(panel)
        self.stamps = [stamp for stamp, side in self.events]

    def state(self, second, maker_side):
        start = bisect_right(self.stamps, second - 8 * self.duration)
        stop = bisect_right(self.stamps, second)
        total = 0
        signed = 0
        for stamp, sign in self.events[start:stop]:
            weight = exp((stamp - second) / self.duration)
            total += weight
            signed += weight * sign
        intensity = self.mu + self.coefficient * total
        return [log1p(intensity / self.mu), maker_side * signed / (1 + total), log1p(total)]


def features(panel, signal, history, second, side):
    bid, ask, age, proxy, width, proxy_age, filtered, error, short, slow = signal
    mid = (bid + ask) / 20000
    price = mid if side == 1 else 1 - mid
    own = [1, side, price, (ask - bid) / 100, mid * (1 - mid), log1p(age / 1000),
           second / 3600]
    own.extend(int(panel["symbol"] == asset) for asset in SYMBOLS[1:])
    own.extend([side * short * 100, side * slow * 100])
    gap = side * (proxy - mid) * 100
    clipped = min(ask / 10000, max(bid / 10000, proxy))
    other = [gap, side * (proxy - clipped) * 100, width / 100, log1p(proxy_age / 1000),
             side * (filtered - mid) * 100, error * 100]
    return own + other + history.state(second, side)


def matrix(values, names):
    return values[:, [FIELDS.index(name) for name in names]]


def standardize(values, train):
    mean = values[train].mean(axis=0)
    scale = values[train].std(axis=0)
    mean[0] = 0
    scale[scale < 1e-9] = 1
    return np.clip((values - mean) / scale, -8, 8)


def ridge(values, target, train):
    adjusted = standardize(values, train)
    design = adjusted[train]
    penalty = 20 * np.eye(design.shape[1])
    penalty[0, 0] = 0
    coefficients = np.linalg.solve(design.T @ design + penalty, design.T @ target[train])
    return adjusted @ coefficients


def rate_fit(values, mask, duration, outcome):
    """Proportional cause-specific rate with an exponential baseline."""
    adjusted = standardize(values, mask)
    design = adjusted[mask]
    observed = outcome[mask].astype(float)
    exposure = duration[mask]

    def objective(coef):
        score = design @ coef
        expected = exposure * np.exp(score)
        loss = expected.sum() - observed @ score + 10 * (coef[1:] @ coef[1:])
        gradient = design.T @ (expected - observed)
        gradient[1:] += 20 * coef[1:]
        return loss, gradient

    initial = np.zeros(design.shape[1])
    initial[0] = np.log(max(1, observed.sum()) / exposure.sum())
    result = minimize(objective, initial, jac=True, method="L-BFGS-B")
    if not result.success:
        raise ArithmeticError(result.message)
    return np.exp(np.clip(adjusted @ result.x, -20, 5))


def incidence(touch, replace, seconds):
    total = touch + replace
    return touch / total * (-np.expm1(-seconds * total))
