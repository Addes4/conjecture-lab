"""Exact first differences of the expected record-component counts.

A compressed tree is (length, children). A length includes the endpoint
of its segment. Children form a tuple and there are never exactly one.
No operation here expands a segment into individual vertices.
"""

from fractions import Fraction
from math import comb, factorial, prod


def order(tree):
    length, children = tree
    return length + sum(order(child) for child in children)


def leaf_count(tree):
    _, children = tree
    if not children:
        return 1
    return sum(leaf_count(child) for child in children)


def threshold(leaves):
    """The sufficient bound K(L) in the paper, not a conjectured minimum."""
    segments = 4 * leaves
    gap = (segments + 1) * (leaves + 1) + 1
    width = gap * 2**segments
    mass = segments**2 * 4**segments
    numerator = mass * 2**leaves * factorial(leaves) * (width + leaves + 1) ** leaves
    depth = 1 + max(numerator, segments * width ** (segments + 1))
    return 1 + depth + 2 * width + factorial(segments + 1) * width


def add_term(result, key, change):
    value = result.get(key, 0) + change
    if value:
        result[key] = value
    else:
        result.pop(key, None)


def add(left, right, scale=1):
    result = left.copy()
    for key, value in right.items():
        add_term(result, key, scale * value)
    return result


def multiply(left, right):
    result = {}
    for (power, degree), value in left.items():
        for (other_power, other_degree), other_value in right.items():
            key = power + other_power, degree + other_degree
            add_term(result, key, value * other_value)
    return result


def shift(poly, length):
    return {(power + length, degree): value for (power, degree), value in poly.items()}


def collect_terms(tree, start, terms):
    """Return G in (s,xi) and accumulate branching terms at their pole offsets."""
    length, children = tree
    height = start + length
    pieces = [collect_terms(child, height, terms) for child in children]
    product = {(0, 0): 1}
    for piece in pieces:
        product = multiply(product, piece)
    if len(children) >= 2:
        interaction = add(product, {(0, 0): len(children) - 1})
        for piece in pieces:
            interaction = add(interaction, piece, -1)
        for (power, degree), value in interaction.items():
            add_term(terms, (height, power, degree), value)
    variable = {(0, 1): 1}
    return add(variable, shift(add(product, variable, -1), length))


def kernel_terms(tree):
    terms = {}
    root = collect_terms(tree, 0, terms)
    for (power, degree), value in root.items():
        add_term(terms, (0, power, degree), -value)
    return terms


def kernel(index, offset, power, degree):
    if index < power:
        return Fraction(0)
    if degree == 0:
        # A constant in xi gives a single spike, not a rational tail.
        return Fraction(int(index == power), index + offset)
    numerator = factorial(degree) * comb(index - power + degree - 1, degree - 1)
    start = index + offset
    return Fraction(numerator, prod(range(start, start + degree + 1)))


def first_difference(terms, index):
    """e_(index+1) - e_index, with the sequence padded by zeros on the right."""
    return sum((value * kernel(index, *key) for key, value in terms.items()), Fraction(0))


def comparison_points(terms, size):
    """Test every spike and enough integers in each gap for polynomial identity."""
    poles = set()
    breaks = {0, size + 1}
    for offset, power, degree in terms:
        breaks.add(power)
        if degree:
            poles.update(range(offset, offset + degree + 1))
    start = 1
    for stop in sorted(breaks):
        if stop == 0:
            continue
        # Each non-spike kernel is proper with simple poles in this set.
        yield from range(start, min(stop, start + len(poles)))
        if stop <= size:
            yield stop
        start = stop + 1


def compare(first, second):
    """Return (equal vectors, sample count, first different first-difference index).

    Different orders are detected immediately. For equal orders n, e_(n+1)=0
    for both trees, so comparing all first differences is sufficient.
    """
    size = order(first)
    if size != order(second):
        return False, 0, None
    difference = add(kernel_terms(first), kernel_terms(second), -1)
    samples = 0
    for index in comparison_points(difference, size):
        samples += 1
        if first_difference(difference, index):
            return False, samples, index
    return True, samples, None


def subdivide(tree, factor, at_root=True):
    """Replace each original edge by a path of `factor` edges."""
    length, children = tree
    initial = int(at_root)
    new_length = initial + (length - initial) * factor
    return new_length, tuple(subdivide(child, factor, False) for child in children)
