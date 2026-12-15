"""Two independent searches for the least odd abundant exception to A125225."""

import hashlib
from math import isqrt, prod
from sys import argv


WITNESS = 945 * 1931


def divisors(number):
    small = [d for d in range(1, isqrt(number) + 1) if number % d == 0]
    return small + [number // d for d in reversed(small) if d * d != number]


def reachable(parts, target):
    # The nth bit records whether n can be made with the parts processed so far.
    bits = 1
    mask = (1 << (target + 1)) - 1
    for part in parts:
        if part > target:
            break
        bits = (bits | (bits << part)) & mask
        if bits >> target:
            return True
    return False


def sieve_search(limit):
    proper = [0] * (limit + 1)
    for divisor in range(1, limit // 3 + 1, 2):
        for number in range(3 * divisor, limit + 1, 2 * divisor):
            proper[number] += divisor
    successes = []
    for number in range(1, limit + 1, 2):
        if proper[number] <= number:
            continue
        # It is cheaper to find the omitted divisors than the selected ones.
        omitted = proper[number] - (number - 1)
        if not reachable(divisors(number)[:-1], omitted):
            return successes, number
        successes.append(number)
    return successes, None


def prime_powers(number, primes):
    factors = []
    for prime in primes:
        if prime * prime > number:
            break
        if number % prime:
            continue
        powers = [1]
        while number % prime == 0:
            number //= prime
            powers.append(powers[-1] * prime)
        factors.append(powers)
    if number > 1:
        factors.append([1, number])
    return factors


def selection(parts, target):
    """Find a certificate by descending inclusion and exclusion."""
    prefix = [0]
    for part in parts:
        prefix.append(prefix[-1] + part)

    def visit(count, left):
        if left == 0:
            return []
        if prefix[count] < left:
            return None
        largest = parts[count - 1]
        if largest <= left:
            smaller = visit(count - 1, left - largest)
            if smaller is not None:
                return smaller + [largest]
        return visit(count - 1, left)

    return visit(len(parts), target)


def factor_search(limit):
    primes = []
    for candidate in range(3, isqrt(limit) + 1, 2):
        if all(candidate % prime for prime in primes):
            primes.append(candidate)
    successes = []
    for number in range(1, limit + 1, 2):
        factors = prime_powers(number, primes)
        if prod(sum(powers) for powers in factors) <= 2 * number:
            continue
        parts = [1]
        for powers in factors:
            parts = [part * power for part in parts for power in powers]
        parts.sort()
        chosen = selection(parts[:-1], number - 1)
        if chosen is None:
            return successes, number
        if len(chosen) != len(set(chosen)) or sum(chosen) != number - 1:
            raise AssertionError(f"Invalid representation for {number}")
        if not all(number % d == 0 and d > 0 for d in chosen):
            raise AssertionError(f"Invalid divisor for {number}")
        successes.append(number)
    return successes, None


def check_witness():
    parts = divisors(WITNESS)
    remaining = [part for part in parts if part % 1931]
    if not (WITNESS % 2 == 1 and sum(parts) > 2 * WITNESS):
        raise AssertionError("Number is not odd and abundant")
    if remaining != divisors(945) or sum(remaining) >= (WITNESS - 1) % 1931:
        raise AssertionError("Residue obstruction failed")
    first = next(h for h in range(1, 12) if reachable(parts[:-1], WITNESS - h))
    if first != 11 or not reachable(parts[:-1], WITNESS):
        raise AssertionError("Incorrect nearest smaller sum or semiperfect status")
    base_sums = {0}
    for divisor in remaining:
        base_sums |= {value + divisor for value in base_sums}
    if set(range(1921)) - base_sums != {2, 1918}:
        raise AssertionError("Seed interval is incomplete")
    print(f"n={WITNESS}, divisors={len(parts)}, sigma={sum(parts)}, 2n={2 * WITNESS}")
    print(f"Nonmultiples sum to {sum(remaining)}; target residue {(WITNESS - 1) % 1931}.")
    print(f"n is representable by proper divisors; nearest strictly lower sum is n-{first}.")
    print("Missing sums for 945 in [0,1920]: 2 and 1918.")


def check_minimum():
    successes, failure = sieve_search(WITNESS)
    if failure != WITNESS or len(successes) != 3629:
        raise AssertionError("Unexpected result in the sieve search")
    if factor_search(WITNESS) != (successes, failure):
        raise AssertionError("Independent searches disagree")
    stream = "".join(f"{number}\n" for number in successes).encode("ascii")
    print(f"Both searches: {len(successes)} earlier odd abundant numbers, first failure {failure}.")
    print("SHA-256 of earlier numbers:", hashlib.sha256(stream).hexdigest())


if __name__ == "__main__":
    check_witness()
    if "--minimum" in argv:
        check_minimum()
