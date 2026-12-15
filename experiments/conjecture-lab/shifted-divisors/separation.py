"""Test both signs of the divisor-sum separation, retaining negative controls."""

from verify import divisors, prime_powers


def proper_counts(parts, limit):
    counts = [1] + [0] * limit
    for part in parts[:-1]:
        for index in range(limit, part - 1, -1):
            counts[index] += counts[index - part]
    return counts


def largest_gap(number, parts):
    # Traverse all suffixes of the ordered prime-power factorization.
    suffix = number
    best = 0
    for powers in prime_powers(number, range(2, number + 1)):
        outside = sum(part for part in parts if part % suffix)
        best = max(best, suffix - outside)
        suffix //= powers[-1]
    return best


def check(limit=3000, width=32):
    covered = 0
    uncovered = 0
    negative_hits = 0
    product_failures = 0
    for number in range(2, limit + 1):
        parts = divisors(number)
        gap = largest_gap(number, parts)
        counts = proper_counts(parts, number + width)
        for shift in range(1, min(number, width + 1)):
            negative = counts[number - shift]
            equal = counts[number + shift] == counts[number] * counts[shift]
            if gap > shift:
                covered += 1
                if negative or not equal:
                    raise AssertionError((number, shift, gap))
            else:
                uncovered += 1
                negative_hits += int(negative > 0)
                product_failures += int(not equal)
    print(f"Certified by a separating suffix: {covered} cases, zero failures.")
    print(f"Without that certificate: {uncovered} cases.")
    print(f"Negative shifts represented: {negative_hits}; product identity failures: {product_failures}.")


if __name__ == "__main__":
    check()
