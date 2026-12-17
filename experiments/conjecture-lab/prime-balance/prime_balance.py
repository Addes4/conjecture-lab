"""Exact counts and a numerical check of the A396949 saddle point."""

from math import ceil, exp, expm1, isclose, isqrt, log, log1p, log2, pi, sqrt


def odd_primes(limit):
    sieve = bytearray([1]) * (limit + 1)
    for prime in range(2, isqrt(limit) + 1):
        if sieve[prime]:
            for multiple in range(prime * prime, limit + 1, prime):
                sieve[multiple] = 0
    return [prime for prime in range(3, limit + 1, 2) if sieve[prime]]


def fits(odd_part, balance, limit):
    # Negative balances occur mid-search; a later prime may restore the balance.
    if balance < 0:
        return odd_part <= limit << (-balance)
    return odd_part << balance <= limit


def counts(limit):
    """Count even members, odd members, and the relaxed count B(log2(limit)-1)."""
    primes = odd_primes(limit.bit_length())
    even = 0
    odd = 0
    relaxed = 0

    def visit(start, odd_part, balance):
        nonlocal even, odd, relaxed
        if balance == 0:
            odd += 1
        if fits(odd_part, balance + 1, limit):
            relaxed += 1
            if balance >= 0:
                even += 1
        for i in range(start, len(primes)):
            prime = primes[i]
            product = odd_part * prime
            surplus = balance + prime - 2
            # The cost of first including p increases strictly with p.
            if not fits(product, surplus, limit):
                break
            while fits(product, surplus, limit):
                visit(i + 1, product, surplus)
                product *= prime
                surplus -= 1

    visit(0, 1, 0)
    return even, odd, relaxed


def moments(scale, primes, base=2):
    """Return K, -K' and K'' for the finite product over the supplied primes."""
    log_product = 0.0
    mean = 0.0
    variance = 0.0
    for prime in primes:
        entry = prime - 1
        step = log2(prime / base) / log2(base)
        weight = exp(-scale * entry) / expm1(scale * step)
        inclusion = weight / (1 + weight)
        mean_steps = step / -expm1(-scale * step)
        active_mean = entry + mean_steps
        active_variance = exp(-scale * step) * mean_steps ** 2
        log_product += log1p(weight)
        mean += inclusion * active_mean
        variance += inclusion * (active_variance + (1 - inclusion) * active_mean ** 2)
    return log_product, mean, variance


def saddle_point(power, cutoff=50, base=2):
    """Return the numerical saddle and its prime range, log product and variance."""
    target = power - (base - 1)
    if target <= 0:
        raise ValueError("The saddle point needs a positive cost budget")
    low = 1 / sqrt(target)
    while True:
        primes = [prime for prime in odd_primes(ceil(cutoff / low) + 1) if prime > base]
        if moments(low, primes, base)[1] >= target:
            break
        low /= 2
    high = low * 2
    while moments(high, primes, base)[1] > target:
        high *= 2
    for _ in range(55):
        scale = (low + high) / 2
        if moments(scale, primes, base)[1] > target:
            low = scale
        else:
            high = scale
    log_product, mean, variance = moments(scale, primes, base)
    if not isclose(mean, target, rel_tol=1e-11):
        raise ArithmeticError("Saddle point equation did not converge")
    return scale, primes, log_product, variance


def log_estimate(power, cutoff=50, base=2):
    scale, _, log_product, variance = saddle_point(power, cutoff, base)
    target = power - (base - 1)
    return scale * target + log_product - log(scale * sqrt(2 * pi * variance))


def check_counts():
    # Independent sieve of omega + Omega - sopf, including the prime 2.
    limit = 1_000_000
    difference = [0] * (limit + 1)
    for prime in [2] + odd_primes(limit):
        for multiple in range(prime, limit + 1, prime):
            difference[multiple] += 1 - prime
        power = prime
        while power <= limit:
            for multiple in range(power, limit + 1, power):
                difference[multiple] += 1
            power *= prime

    even = 0
    odd = 0
    for number in range(1, limit + 1):
        if difference[number] == 0:
            if number % 2:
                odd += 1
            else:
                even += 1
        if number <= 512 or number in (999, 10000, 65536, 99999, limit):
            if counts(number)[:2] != (even, odd):
                raise AssertionError(f"Count mismatch at {number}")
    print(f"Independent sieve at {limit:,}: {even:,} even, {odd:,} odd, {even + odd:,} total")


def compare():
    print(" t      A(2^t)   odd terms      B(t-1)    saddle point    A/estimate   B/estimate")
    for power in (10, 20, 30, 40, 50, 60, 70, 80, 90, 100):
        even, odd, relaxed = counts(2 ** power)
        total = even + odd
        estimate = exp(log_estimate(power))
        if not isclose(estimate, exp(log_estimate(power, 80)), rel_tol=1e-11):
            raise ArithmeticError("Numerical estimate sensitive to truncation")
        print(f"{power:3} {total:11,} {odd:11,} {relaxed:11,} {estimate:15,.2f}"
              f" {total / estimate:13.6f} {relaxed / estimate:12.6f}")


if __name__ == "__main__":
    check_counts()
    compare()
