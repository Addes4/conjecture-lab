"""Check the A396949 saddle well beyond exact enumeration, by independent batches."""

from bisect import bisect_right
from math import exp, expm1, floor, log1p, log2, pi, sqrt
from random import Random
from statistics import mean, stdev

from prime_balance import saddle_point


def support_table(scale, primes):
    # A sum of -log(P(inactive)) lets one exponential draw skip a run of
    # absent primes. Prime 3 will instead be summed out exactly.
    hazards = []
    entries = []
    cumulative = 0.0
    for prime in primes:
        if prime == 3:
            continue
        step = log2(prime / 2)
        weight = exp(-scale * (prime - 1)) / expm1(scale * step)
        cumulative += log1p(weight)
        hazards.append(cumulative)
        entries.append((prime - 1, step))
    return hazards, entries


def draw_other_primes(random, scale, hazards, entries):
    cost = 0.0
    balance = 0
    position = random.expovariate(1)
    index = bisect_right(hazards, position)
    while index < len(entries):
        entry, step = entries[index]
        exponent = 1 + floor(random.expovariate(scale * step))
        cost += entry + step * exponent
        balance += entry - exponent
        position = hazards[index] + random.expovariate(1)
        index = bisect_right(hazards, position, index + 1)
    return cost, balance


def completions(slack, balance):
    """Number of allowed exponents of 3, including the choice of no factor 3."""
    if slack < -1:
        return 0, 0
    room = max(0, floor((slack - 2) / log2(1.5)))
    relaxed = int(slack >= 0) + room
    even = int(slack >= 0 and balance >= 0) + max(0, min(room, balance + 2))
    odd = int(balance == 0)
    if balance + 2 >= 1 and 2 + (balance + 2) * log2(1.5) <= slack + 1:
        odd += 1
    return even + odd, relaxed


def batch(power, seed, samples, scale, table, normalizer):
    random = Random(seed)
    total = 0.0
    relaxed = 0.0
    for _ in range(samples):
        cost, balance = draw_other_primes(random, scale, *table)
        slack = power - 1 - cost
        actual_count, relaxed_count = completions(slack, balance)
        if actual_count or relaxed_count:
            # The exponential tilt cancels for each possible completion.
            weight = exp(-scale * slack) * normalizer
            total += actual_count * weight
            relaxed += relaxed_count * weight
    return total / samples, relaxed / samples


def experiment(power, batches=24, samples=4000):
    scale, primes, _, variance = saddle_point(power)
    table = support_table(scale, primes)
    absent_three = 1 / (1 + exp(-2 * scale) / expm1(scale * log2(1.5)))
    normalizer = scale * sqrt(2 * pi * variance) * absent_three
    estimates = []
    for index in range(batches):
        seed = 1_234_567 + 100 * power + index
        estimates.append(batch(power, seed, samples, scale, table, normalizer))
    output = [str(power)]
    for values in zip(*estimates):
        output.append(f"{mean(values):.6f}")
        output.append(f"{stdev(values) / sqrt(batches):.6f}")
    print(",".join(output), flush=True)


if __name__ == "__main__":
    print("t,A_over_saddle,A_se,B_over_saddle,B_se")
    for power in (20, 100, 300, 1000, 10000, 100000, 1000000):
        experiment(power)
