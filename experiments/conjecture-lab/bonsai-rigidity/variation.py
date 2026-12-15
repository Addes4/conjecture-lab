"""Test the first-variation arguments by differentiating the segment recursion.

All lengths are rounded lengths. A zero length is kept in the expression
so its variation is still visible. No group or contraction formula from
the proof is used for computing a derivative.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

from kernels import add, multiply, shift
from verify import trees


def positions(tree, path=(), parent=0):
    length, children = tree
    height = parent + length
    yield path, tree, parent, height
    for index, child in enumerate(children):
        yield from positions(child, path + (index,), height)


def replace(tree, path, replacement, canonical=False):
    if not path:
        return replacement
    length, children = tree
    updated = list(children)
    updated[path[0]] = replace(children[path[0]], path[1:], replacement, canonical)
    if canonical:
        updated.sort()
    return length, tuple(updated)


def marked_tree(tree, path, subtree):
    # A negative length marks one vertex of the positive-length skeleton.
    length, children = subtree
    return replace(tree, path, (-length, children), canonical=True)


@lru_cache(maxsize=512)
def gradient(tree):
    length, children = tree
    product = {(0, 0): 1}
    columns = []
    for child in children:
        value, child_columns = gradient(child)
        columns = [multiply(column, value) for column in columns]
        columns.extend(multiply(product, column) for column in child_columns)
        product = multiply(product, value)
    variable = {(0, 1): 1}
    top = shift(add(product, variable, -1), length)
    return add(variable, top), (top,) + tuple(shift(column, length) for column in columns)


def independent(columns):
    """Sparse elimination over the rationals."""
    pivots = {}
    for residual in columns:
        while residual:
            leading = max(residual)
            coefficient = residual[leading]
            if leading not in pivots:
                pivots[leading] = {
                    key: Fraction(value, coefficient) for key, value in residual.items()
                }
                break
            residual = add(residual, pivots[leading], -coefficient)
        if not residual:
            return False
    return True


def check_orbits(tree, counts):
    _, columns = gradient(tree)
    by_orbit = {}
    for (path, subtree, _, _), column in zip(positions(tree), columns, strict=True):
        marker = marked_tree(tree, path, subtree)
        assert by_orbit.setdefault(marker, column) == column
    assert independent(by_orbit.values())
    counts["orbit tests"] += 1
    counts["orbits"] += len(by_orbit)


def perturbed(tree, bump, expected):
    # Heights are twice their rounded values, plus one at the marked endpoint.
    # The derivative weights are actual segment lengths, even for a zero segment.
    value, columns = gradient(tree)
    assert value == expected
    derivative = {}
    for (path, (length, _), _, _), column in zip(positions(tree), columns, strict=True):
        actual = 2 * length + int(path == bump)
        if path and path[:-1] == bump:
            actual -= 1
        assert actual > 0
        derivative = add(derivative, column, actual)
    return tuple(sorted(derivative.items()))


def check_refinements(tree, entries, value, counts):
    by_split = defaultdict(set)
    for path, (length, children), parent, height in entries:
        for size in range(2, len(children)):
            seen = set()
            for indices in combinations(range(len(children)), size):
                grouped = tuple(children[index] for index in indices)
                rest = tuple(child for index, child in enumerate(children) if index not in indices)
                replacement = length, rest + ((0, grouped),)
                expanded = replace(tree, path, replacement)
                derivative = perturbed(expanded, path + (len(rest),), value)
                assert derivative not in seen
                counts["zero branch comparisons"] += len(seen)
                seen.add(derivative)
        for split in range(parent + 1, height):
            if any(other == split for _, _, _, other in entries):
                continue
            tail = height - split, children
            replacement = split - parent, (tail, (0, ()))
            expanded = replace(tree, path, replacement)
            derivative = perturbed(expanded, path + (1,), value)
            assert derivative not in by_split[split]
            counts["zero leaf comparisons"] += len(by_split[split])
            by_split[split].add(derivative)


def check_choices(tree, counts):
    entries = list(positions(tree))
    heights = Counter(height for _, _, _, height in entries)
    excess = len(entries) - len(heights)
    if excess > 1:
        return
    value, _ = gradient(tree)
    if excess == 1:
        first, second = [
            (path, subtree) for path, subtree, _, height in entries if heights[height] == 2
        ]
        same_orbit = marked_tree(tree, *first) == marked_tree(tree, *second)
        same_variation = perturbed(tree, first[0], value) == perturbed(tree, second[0], value)
        assert same_variation == same_orbit
        counts["tied height comparisons"] += 1
    else:
        check_refinements(tree, entries, value, counts)


def main():
    counts = Counter()
    for size in range(1, 15):
        batch = trees(size)
        assert len(set(batch)) == len(batch)
        for tree in batch:
            if size <= 12:
                check_orbits(tree, counts)
            check_choices(tree, counts)
    for name, count in sorted(counts.items()):
        print(f"{name}: {count:,}")


if __name__ == "__main__":
    main()
