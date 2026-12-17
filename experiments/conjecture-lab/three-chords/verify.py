"""Count supports and subtrees by the six chord endpoints on the outer cycle."""

from fractions import Fraction
from math import comb


def combine(first, second):
    """Combine independent choices with additive orders."""
    count, total = first
    ways, added = second
    return count * ways, total * ways + count * added


def section(length, chord, ends, joined, trees):
    """Count selected internal vertices, with the endpoints handled separately."""
    if ends == 0:
        return 1, 0
    if ends == 1:
        return length + 1, comb(length + 1, 2)
    if joined and not chord:
        return 1, length
    if not joined and chord and not trees:
        return 0, 0

    # When at least one interior vertex is missing, the missing interval is unique.
    count = comb(length + 1, 2)
    total = length * (length + 1) * (length - 1) // 3
    full = 0
    if joined:
        full = length + 2 if trees else 1
    elif trees:
        full = length + 1
    return count + full, total + length * full


def anchored(lengths, selected, split, trees):
    result = (1, len(selected))
    for index, length in enumerate(lengths):
        ends = (index in selected) + ((index + 1) % 6 in selected)
        choices = section(length, index % 2 == 0, ends, index != split, trees)
        result = combine(result, choices)
    return result


def moments(lengths, trees):
    """The six paths alternate between chorded and plain, starting with chorded."""
    count = sum(comb(length + 1, 2) for length in lengths)
    total = sum(comb(length + 2, 3) for length in lengths)
    for start in range(6):
        selected = set()
        for step in range(5):
            selected.add((start + step) % 6)
            ways, order_sum = anchored(lengths, selected, None, trees)
            count += ways
            total += order_sum

    # The full ring needs one broken section for trees, zero or one for supports.
    splits = list(range(6))
    if not trees:
        splits.append(None)
    for split in splits:
        ways, order_sum = anchored(lengths, set(range(6)), split, trees)
        count += ways
        total += order_sum
    return count, total


def gap(lengths):
    supports, support_total = moments(lengths, False)
    trees, tree_total = moments(lengths, True)
    return Fraction(support_total, supports) - Fraction(tree_total, trees)


def check():
    first = (40, 213, 1, 213, 40, 1288)
    second = (50, 623, 2, 623, 50, 3748)
    contracted = (50, 623, 1, 623, 50, 3748)
    for lengths in (first, second, contracted):
        print(sum(lengths) + 6, moments(lengths, False), moments(lengths, True))
    if not Fraction(38, 1000) < gap(first) < Fraction(39, 1000):
        raise ValueError("The short example failed")
    if not Fraction(52, 100) < gap(second) < Fraction(53, 100):
        raise ValueError("The bipartite example failed")
    before_count, before_sum = moments(second, True)
    after_count, after_sum = moments(contracted, True)
    increase = Fraction(after_sum, after_count) - Fraction(before_sum, before_count)
    if not Fraction(238, 100) < increase < Fraction(239, 100):
        raise ValueError("The contraction comparison failed")
    print("Both comparisons and the contraction pass by exact arithmetic.")


if __name__ == "__main__":
    check()
