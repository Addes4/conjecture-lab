"""Cross-check the compressed formula against pruning and actual permutations."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial

from kernels import (
    collect_terms,
    compare,
    first_difference,
    kernel,
    kernel_terms,
    leaf_count,
    order,
    subdivide,
    threshold,
)


def graft(children):
    if len(children) == 1:
        length, descendants = children[0]
        return length + 1, descendants
    return 1, tuple(sorted(children))


def forests(size, first_size=1, first_index=0):
    if size == 0:
        yield ()
        return
    for block in range(first_size, size + 1):
        choices = trees(block)
        start = first_index if block == first_size else 0
        for index in range(start, len(choices)):
            for rest in forests(size - block, block, index):
                yield (choices[index],) + rest


@cache
def trees(size):
    return tuple(graft(children) for children in forests(size - 1))


def ordinary(tree):
    """Independent checks work on uncompressed tuples of child trees."""
    length, children = tree
    full = tuple(sorted(ordinary(child) for child in children))
    for _ in range(length - 1):
        full = (full,)
    return full


@cache
def size_of(tree):
    return 1 + sum(size_of(child) for child in tree)


def removals(tree):
    # Keep multiplicities: each possible location of the maximum label matters.
    for index, child in enumerate(tree):
        rest = tree[:index] + tree[index + 1:]
        yield rest
        for shortened in removals(child):
            yield tuple(sorted(rest + (shortened,)))


@cache
def pruning(tree):
    """Condition on the maximum label (Lillo--Rosas, Proposition 6.2)."""
    size = size_of(tree)
    sums = [Fraction(0)] * (size + 1)
    sums[size] = Fraction(1)
    for remaining in removals(tree):
        sums[size - size_of(remaining)] += 1
        for index, value in enumerate(pruning(remaining)):
            sums[index] += value
    return tuple(value / size for value in sums)


def by_permutations(tree):
    parents = []

    def visit(current, parent):
        vertex = len(parents)
        parents.append(parent)
        for child in current:
            visit(child, vertex)

    visit(tree, -1)
    size = len(parents)
    counts = Counter()
    for labels in permutations(range(size)):
        leaders = [0]
        for vertex in range(1, size):
            previous = leaders[parents[vertex]]
            if labels[vertex] > labels[previous]:
                leaders.append(vertex)
            else:
                leaders.append(previous)
        counts.update(Counter(leaders).values())
    return tuple(Fraction(counts[k], factorial(size)) for k in range(size + 1))


def check_levels(tree, full):
    levels = Counter()

    def visit(current, depth):
        levels[depth] += 1
        levels[depth + 1] -= 1
        for child in current:
            visit(child, depth + 1)

    visit(full, 0)
    derivative = Counter()
    for (power, degree), value in collect_terms(tree, 0, {}).items():
        derivative[power] += degree * value
    assert derivative == levels


def check_small():
    # A000081, starting at n=1. Generation uses only unordered child multisets.
    totals = [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766]
    shapes = 0
    labelings = 0
    comparisons = 0
    for size, total in enumerate(totals, 1):
        batch = trees(size)
        assert len(set(batch)) == len(batch) == total
        for tree in batch:
            full = ordinary(tree)
            assert size_of(full) == size == order(tree)
            expected = pruning(full)
            assert sum(k * value for k, value in enumerate(expected)) == size
            if size > 1:
                predicted = Fraction(leaf_count(tree), size * (size - 1))
                if len(full) == 1:
                    predicted += Fraction(1, size)
                assert expected[-2] == predicted
            if size <= 7:
                assert by_permutations(full) == expected
                labelings += factorial(size)
            terms = kernel_terms(tree)
            padded = expected + (0, 0, 0)
            for index in range(1, size + 3):
                assert first_difference(terms, index) == padded[index + 1] - padded[index]
            check_levels(tree, full)
            shapes += 1
        if size <= 7:
            for left, right in combinations(batch, 2):
                equal, _, _ = compare(left, right)
                assert equal == (pruning(ordinary(left)) == pruning(ordinary(right)))
                leaves = max(leaf_count(left), leaf_count(right))
                factor = 2 * leaves * (leaves + 1) + 2
                equal_after, _, _ = compare(subdivide(left, factor), subdivide(right, factor))
                assert not equal_after
                comparisons += 1
    print(f"Pruning and depth identities: {shapes:,} trees through order 12.")
    print(f"Direct permutations: {labelings:,} labelings through order 7.")
    print(f"Compressed comparisons: {comparisons:,} pairs before and after subdivision.")


def check_poles():
    checks = 0
    for degree in range(1, 9):
        for power, offset in [(0, 0), (4, 2), (2**90, 2**40 + 3)]:
            for distance in (1, 3, 9, 101):
                index = power + distance
                expanded = sum(
                    Fraction((-1)**j * comb(degree, j), index + offset + j)
                    for j in range(degree + 1)
                )
                expanded *= comb(distance + degree - 1, degree - 1)
                assert expanded == kernel(index, offset, power, degree)
                checks += 1
    print(f"Partial-fraction checks: {checks}, including 91-bit breakpoints.")


def check_pairs():
    leaf = (1, ())
    first = ((2, ()),)
    second = (leaf, leaf)
    for step in range(1, 5):
        left = graft(first + (graft(second),))
        right = graft(second + (graft(first),))
        first = (left,)
        second = (right,)
        size = 2**(step + 2) - 2
        assert left != right and order(left) == order(right) == size
        scale = Fraction(factorial(step)**2, 2 * factorial(2*step + 1))
        left_terms = kernel_terms(left)
        right_terms = kernel_terms(right)
        actual = Fraction(0)
        target = {1: -2 * scale, 2: scale}
        for index in range(size, 0, -1):
            actual -= first_difference(left_terms, index) - first_difference(right_terms, index)
            assert actual == target.get(index, 0)
        print(f"Near pair: order {size}, delta at 2 = {scale}, identical at all larger sizes.")


def check_long_segments():
    # The two trees have the same endpoint heights and degrees. A leaf changes parent.
    first = (1, ((1, ((2, ()), (3, ()))), (2, ())))
    second = (1, ((1, ((1, ()), (3, ()))), (3, ())))
    factor = max(threshold(3), 10**80)
    left = subdivide(first, factor)
    right = subdivide(second, factor)
    assert order(left) == order(right) == 1 + 8 * factor
    equal, samples, witness = compare(left, right)
    assert not equal and samples == 9 and witness == factor
    difference = first_difference(kernel_terms(left), witness)
    difference -= first_difference(kernel_terms(right), witness)
    assert difference == Fraction(1, 2 * factor + 3)
    assert compare(left, (left[0], tuple(reversed(left[1]))))[0]
    print(f"Subdivision factor {factor:.0e}: first unequal difference at k = factor after {samples} samples.")


if __name__ == "__main__":
    check_small()
    check_poles()
    check_pairs()
    check_long_segments()
