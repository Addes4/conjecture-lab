"""Class-conditional likelihoods. Each input array is one time-ordered run."""

import numpy as np


WINDOW = 8
BOUND = float(np.log(19))
MAX_ERROR = 4.0
UNKNOWN = "Insufficient evidence"
METHODS = ("AR(1)", "Summary", "Spectral", "HMM")


def gaussian(errors, scale):
    squared = np.square(errors / scale)
    # The normalizing constant cancels in the likelihood ratio.
    return -np.log(scale) - 0.5 * squared, squared


def autoregression(runs):
    values = np.concatenate(runs)
    mean = values.mean(axis=0)
    scale = values.std(axis=0).clip(min=0.2)
    # Form lagged pairs *before* pooling. Never predict across a run boundary.
    previous = np.concatenate([run[:-1] for run in runs]) - mean
    current = np.concatenate([run[1:] for run in runs]) - mean
    slope = (previous * current).sum(axis=0) / (np.square(previous).sum(axis=0) + 1)
    slope = slope.clip(-0.98, 0.98)
    noise = (current - slope * previous).std(axis=0).clip(min=0.2)

    def score(run):
        centered = run - mean
        errors = centered[1:] - slope * centered[:-1]
        first_log, first_error = gaussian(centered[:1], scale)
        rest_log, rest_error = gaussian(errors, noise)
        return np.vstack([first_log, rest_log]), np.vstack([first_error, rest_error])

    return score


def features(run, method):
    count = len(run) // WINDOW
    blocks = run[:count * WINDOW].reshape(count, WINDOW, -1)
    if method == "Summary":
        return np.hstack([blocks.mean(axis=1), blocks.std(axis=1)])
    amplitudes = np.abs(np.fft.rfft(blocks, axis=1))[:, 1:] / WINDOW
    low, high = np.split(amplitudes, 2, axis=1)
    return np.hstack([low.mean(axis=1), high.mean(axis=1)])


def window_model(runs, method):
    values = np.concatenate([features(run, method) for run in runs])
    mean = values.mean(axis=0)
    scale = values.std(axis=0).clip(min=0.05)

    def score(run):
        return gaussian(features(run, method) - mean, scale)

    return score


def hidden_markov(runs):
    """Two Gaussian states; hard clustering for fitting, forward filtering for scoring."""
    values = np.concatenate(runs)
    centers = np.quantile(values, [0.25, 0.75], axis=0)
    for _ in range(12):
        distances = np.square(values[:, None] - centers).sum(axis=2)
        states = distances.argmin(axis=1)
        for index in range(2):
            members = values[states == index]
            if len(members):
                centers[index] = members.mean(axis=0)
    scales = np.ones_like(centers)
    for index in range(2):
        members = values[states == index]
        if len(members):
            scales[index] = members.std(axis=0).clip(min=0.2)

    initial = np.ones(2)
    transitions = np.ones((2, 2))
    offset = 0
    for run in runs:
        sequence = states[offset:offset + len(run)]
        initial[sequence[0]] += 1
        np.add.at(transitions, (sequence[:-1], sequence[1:]), 1)
        offset += len(run)
    log_transition = np.log(transitions / transitions.sum(axis=1, keepdims=True))

    def score(run):
        emissions, squared = gaussian(run[:, None] - centers, scales)
        prior = np.log(initial / initial.sum())
        increments = []
        for emission in emissions.sum(axis=2):
            joint = prior + emission
            likelihood = np.logaddexp.reduce(joint)
            increments.append(likelihood)
            filtered = joint - likelihood
            prior = np.logaddexp.reduce(filtered[:, None] + log_transition, axis=0)
        nearest = squared.mean(axis=2).min(axis=1)
        return np.array(increments)[:, None], nearest[:, None]

    return score


def fit(runs, method):
    if method == "AR(1)":
        return autoregression(runs)
    if method == "HMM":
        return hidden_markov(runs)
    return window_model(runs, method)


def decision(count, score, error):
    if count < WINDOW or error > MAX_ERROR or abs(score) < BOUND:
        return UNKNOWN
    if score > 0:
        return "Training"
    return "Inference"


def trajectory(run, models, method):
    train_log, train_errors = models["Training"](run)
    infer_log, infer_errors = models["Inference"](run)
    contributions = (train_log - infer_log).cumsum(axis=0)
    scores = contributions.sum(axis=1)
    errors = np.minimum(train_errors.mean(axis=1).cumsum(), infer_errors.mean(axis=1).cumsum())
    errors /= np.arange(1, len(errors) + 1)
    step = 1
    if method in ("Summary", "Spectral"):
        step = WINDOW
    points = []
    for index, score in enumerate(scores):
        count = (index + 1) * step
        points.append({
            "n": count, "llr": float(score), "error": float(errors[index]),
            "decision": decision(count, score, errors[index]),
            "parts": contributions[index].tolist(),
        })
    return points
