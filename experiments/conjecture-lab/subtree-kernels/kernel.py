"""Exact counts for subdivisions of small multigraphs, including loops."""

from itertools import combinations
from math import comb


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def terminals(edges):
    return sorted({vertex for edge in edges for vertex in edge})


def connected(selected, edges):
    reached = {min(selected)}
    while True:
        previous = len(reached)
        for left, right in edges:
            if left in reached or right in reached:
                reached.update((left, right))
        if len(reached) == previous:
            return previous == len(selected)


def patterns(edges, trees):
    """Fix selected branch vertices and sections joining their two ends."""
    vertices = terminals(edges)
    for selection in subsets(vertices):
        if not selection:
            continue
        selected = set(selection)
        eligible = []
        sections = []
        for index, (left, right) in enumerate(edges):
            ends = int(left in selected) + int(right in selected)
            if ends == 2:
                eligible.append(index)
                sections.append("gap")
            elif ends == 1:
                sections.append("prefix")
            else:
                sections.append("unused")
        for joined in subsets(eligible):
            if trees and len(joined) != len(selected) - 1:
                continue
            if not connected(selected, [edges[index] for index in joined]):
                continue
            statuses = sections.copy()
            for index in joined:
                statuses[index] = "joined"
            yield len(selected), statuses

    # A subtree missing every terminal is an interval inside exactly one path.
    for index in range(len(edges)):
        statuses = ["unused"] * len(edges)
        statuses[index] = "interval"
        yield 0, statuses


def factor(kind, size, trees):
    """Count, then sum of internal orders for a section of `size` new vertices."""
    if kind == "unused":
        return 1, 0
    if kind == "interval":
        return comb(size + 1, 2), comb(size + 2, 3)
    if kind == "prefix":
        return size + 1, comb(size + 1, 2)
    if kind == "joined":
        return 1, size
    if kind != "gap":
        raise ValueError(kind)
    # For trees a single omitted edge is also a gap, with no omitted vertices.
    limit = size + int(trees)
    return comb(limit + 1, 2), 2 * comb(limit + 1, 3)


def moments(edges, sizes, trees):
    count = 0
    total = 0
    for order, statuses in patterns(edges, trees):
        ways = 1
        summed = order
        for kind, size in zip(statuses, sizes, strict=True):
            number, added = factor(kind, size, trees)
            summed = summed * number + ways * added
            ways *= number
        count += ways
        total += summed
    return count, total


def expand(edges, sizes):
    """Return the actual simple graph. Labelled terminals start at zero."""
    vertices = terminals(edges)
    if vertices != list(range(len(vertices))):
        raise ValueError("Use consecutive vertex labels starting at zero")
    order = len(vertices)
    result = set()
    for (left, right), size in zip(edges, sizes, strict=True):
        path = [left, *range(order, order + size), right]
        order += size
        for first, second in zip(path, path[1:]):
            edge = tuple(sorted((first, second)))
            if first == second or edge in result:
                raise ValueError("Not simple")
            result.add(edge)
    return order, result


KERNELS = {
    "two-loops": [(0, 0)] * 2,
    "theta": [(0, 1)] * 3,
    "three-loops": [(0, 0)] * 3,
    "theta-loop": [(0, 0)] + [(0, 1)] * 3,
    "cycle-two-loops": [(0, 0), (1, 1)] + [(0, 1)] * 2,
    "four-paths": [(0, 1)] * 4,
    "triangle-loop": [(0, 0), (0, 1), (0, 2), (1, 2), (1, 2)],
    "doubled-triangle": [(0, 1)] * 2 + [(0, 2)] * 2 + [(1, 2)],
    "doubled-square": [(0, 1)] * 2 + [(2, 3)] * 2 + [(0, 2), (1, 3)],
    "complete-four": list(combinations(range(4), 2)),
}
