"""Reconstruct the finite overcount using only prime factors above three."""

from math import exp, log

from prime_balance import counts, log_estimate, odd_primes, saddle_point


def split_at_three(limit):
    primes = [prime for prime in odd_primes(limit.bit_length()) if prime > 3]
    odds = 0
    absent = 0
    active = 0
    unrestricted = 0

    def visit(start, product, surplus, scale):
        nonlocal odds, absent, active, unrestricted
        # Here product / scale is exactly 3**C_3, possibly nonintegral.
        if surplus == 0:
            odds += 1
        if 2 + surplus >= 1 and 9 * product <= limit * scale:
            odds += 1
        if surplus < 0 and 3 ** (-surplus) * product <= limit * scale * 2 ** (-1 - surplus):
            absent += 1

        numerator = 27 * product
        bound = limit * scale
        index = 0
        while numerator <= bound:
            unrestricted += 1
            if 3 + surplus + index >= 1:
                active += 1
            numerator *= 3
            bound *= 2
            index += 1
        for i in range(start, len(primes)):
            prime = primes[i]
            cost = product * 3 ** (prime - 2) * prime
            if cost > limit * scale:
                break
            new_scale = scale
            new_surplus = surplus + prime - 2
            while cost <= limit * new_scale:
                visit(i + 1, cost, new_surplus, new_scale)
                cost *= prime
                new_scale *= 3
                new_surplus -= 1

    visit(0, 1, 0, 1)
    return odds, absent, active, unrestricted


def compare():
    print("t,odd,lost_without_3,lost_with_3,unrestricted,overcount,asymptotic")
    for power in (10, 20, 30, 40, 50, 60, 70, 80, 90, 100):
        limit = 2 ** power
        even, odd, relaxed = counts(limit)
        odds, absent, active, unrestricted = split_at_three(limit)
        if odds != odd or absent + active != relaxed - even:
            raise ArithmeticError(f"Inconsistent two-to-three decomposition at {power}")
        target = power * log(2, 3)
        scale = saddle_point(target, base=3)[0]
        estimate = exp(log_estimate(target, base=3)) / (scale * log(1.5, 3))
        print(f"{power},{odd},{absent},{active},{unrestricted},{relaxed-even-odd},{estimate:.2f}")


if __name__ == "__main__":
    compare()
