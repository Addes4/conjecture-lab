"""Cross-check exact counts and the conditional sampler on non-dyadic inputs."""

from math import log, log2, sqrt
from random import Random
from sys import argv

from boundary import split_at_three
from prime_balance import counts, log_estimate
from sample_balance import completions


def check_completion(slack, balance):
    # Compare the floor formula with direct enumeration of third-prime exponents.
    count = 0
    relaxed = 0
    for exponent in range(70):
        cost = 0.0
        difference = balance
        if exponent > 0:
            cost = 2 + exponent * log2(1.5)
            difference += 2 - exponent
        if difference == 0 and cost <= slack + 1:
            count += 1
        if cost <= slack:
            relaxed += 1
            if difference >= 0:
                count += 1
    if completions(slack, balance) != (count, relaxed):
        raise AssertionError((slack, balance))


def fast_check():
    random = Random(0)
    for _ in range(10_000):
        check_completion(random.uniform(-3, 36), random.randrange(-16, 52))
    for _ in range(500):
        limit = random.randrange(1, 10 ** 8)
        even, odd, relaxed = counts(limit)
        odds, absent, active, _ = split_at_three(limit)
        if odd != odds or relaxed - even != absent + active:
            raise AssertionError(limit)
    if counts(1_000_000)[:2] != (99, 14):
        raise AssertionError("Unexpected count at one million")
    print("10,000 completion checks and 500 off-grid count comparisons passed.")
    print("A(10^6) = 113 (99 even, 14 odd).")


def constant_diagnostic():
    print("Predicted constant:", 4 * log(2) + 2 * log(log(2)) + 1.5)
    for exponent in range(3, 10):
        power = 10 ** exponent
        scale = log(power)
        adjusted = log_estimate(power) / sqrt(power / scale) - scale + 3.5 * log(scale)
        print(f"t=10^{exponent}: {adjusted:.6f}")


if __name__ == "__main__":
    fast_check()
    if "--constant" in argv:
        constant_diagnostic()
