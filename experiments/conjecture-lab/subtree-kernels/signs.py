"""Integer polynomials for counts, order sums and comparisons of means."""

from math import comb

from kernel import factor, patterns


def add(destination, term, value):
    if value:
        destination[term] = destination.get(term, 0) + value


def trim(poly):
    return {powers: value for powers, value in poly.items() if value}


def coefficients(kind, trees):
    """Cubic interpolation at 0, 1, 2, 3, scaled by 6 to clear denominators."""
    values = [factor(kind, size, trees) for size in range(4)]
    parts = []
    for column in zip(*values):
        first, second, third, fourth = column
        parts.append((
            6 * first,
            -11 * first + 18 * second - 9 * third + 2 * fourth,
            6 * first - 15 * second + 12 * third - 3 * fourth,
            -first + 3 * second - 3 * third + fourth,
        ))
    return list(zip(*parts))


def terms(kind, size, trees):
    if isinstance(size, int):
        count, total = factor(kind, size, trees)
        return [(6 * count, 6 * total)]
    base, = size
    raw = coefficients(kind, trees)
    result = []
    for exponent in range(4):
        count = 0
        total = 0
        for old in range(exponent, 4):
            weight = comb(old, exponent) * base ** (old - exponent)
            count += weight * raw[old][0]
            total += weight * raw[old][1]
        result.append((count, total))
    return result


def extend(current, section, variable):
    """Append a fresh variable only for a section of nonconstant size."""
    extended = {}
    for prefix, (ways, score) in current.items():
        for degree, (number, added) in enumerate(section):
            mass = ways * number
            contribution = score * number + ways * added
            if mass or contribution:
                key = prefix
                if variable:
                    key = prefix + (degree,)
                extended[key] = mass, contribution
    return extended


def moments_poly(edges, sizes, trees):
    """An integer is fixed; (a,) is a + x in the next variable slot."""
    count = {}
    total = {}
    table = {}
    for order, statuses in patterns(edges, trees):
        current = {(): (1, order)}
        for kind, size in zip(statuses, sizes, strict=True):
            if (kind, size) not in table:
                table[kind, size] = terms(kind, size, trees)
            current = extend(current, table[kind, size], isinstance(size, tuple))
        for key, (mass, contribution) in current.items():
            add(count, key, mass)
            add(total, key, contribution)
    return trim(count), trim(total)


def multiply(first, second):
    result = {}
    for left, weight in first.items():
        for right, value in second.items():
            powers = tuple(a + b for a, b in zip(left, right, strict=True))
            add(result, powers, weight * value)
    return trim(result)


def difference(first, second):
    result = first.copy()
    for powers, value in second.items():
        add(result, powers, -value)
    return trim(result)


def evaluate(poly, point):
    result = 0
    for powers, value in poly.items():
        for base, exponent in zip(point, powers, strict=True):
            value *= base ** exponent
        result += value
    return result


def gap(first, second):
    """Numerator for the first mean minus the second mean."""
    return difference(multiply(first[1], second[0]), multiply(first[0], second[1]))
