"""Certificates for edge addition on bridgeless graphs of small cycle rank."""

from itertools import combinations, product

from insertion.longest import addition, longest_cone
from kernel import KERNELS, expand, moments
from signs import gap, moments_poly


SHORT_CASES = {
    "two-loops": 1, "theta": 4, "three-loops": 1, "theta-loop": 4,
    "cycle-two-loops": 3, "four-paths": 5, "triangle-loop": 27,
    "doubled-triangle": 18, "doubled-square": 81, "complete-four": 63,
}


def proof_shape(name, index):
    """Return the starting offset and minimum number of interior vertices."""
    edges = KERNELS[name]
    edge = edges[index]
    if name == "doubled-square" and index >= 4:
        return 1, 3
    if name == "triangle-loop" and index in (1, 2):
        return 1, 3
    if edge[0] == edge[1]:
        return 0, 3
    return 0, 2


def check_long(name, index):
    offset, threshold = proof_shape(name, index)
    polynomial = addition(name, index, offset, threshold)
    transformed = longest_cone(polynomial, index, threshold)
    maxima = [max(term[i] for term in polynomial) for i in range(len(KERNELS[name]))]
    # t=0 and every combination of 0/infinity for the auxiliary variables.
    choices = [(0,) if i == index else (0, maximum) for i, maximum in enumerate(maxima)]
    corners = 0
    for corner in product(*choices):
        if transformed.get(corner, 0) <= 0:
            raise ValueError(("nonpositive corner", name, index, corner))
        corners += 1
    for key, value in transformed.items():
        if value < 0:
            raise ValueError(("negative coefficient", name, index, key, value))
    return len(transformed), corners


def check_cycle():
    # n=4+x, add a chord across one vertex.
    before = moments_poly([(0, 0)], [(3,)], True)
    after = moments_poly(KERNELS["theta"], [0, 1, (1,)], True)
    poly = gap(after, before)
    if poly.get((0,), 0) <= 0 or min(poly.values()) < 0:
        raise ValueError(poly)
    return [poly.get((power,), 0) for power in range(1 + max(term[0] for term in poly))]


def graph_moments(order, edges, spanning_trees):
    count = 0
    total = 0
    for size in range(1, order + 1):
        for selected in combinations(range(order), size):
            ways = spanning_trees(selected, edges)
            count += ways
            total += size * ways
    return count, total


def distance_two_pairs(order, edges):
    neighbours = [set() for _ in range(order)]
    for left, right in edges:
        neighbours[left].add(right)
        neighbours[right].add(left)
    for left, right in combinations(range(order), 2):
        if right not in neighbours[left] and neighbours[left] & neighbours[right]:
            yield left, right


def short_graphs(name):
    edges = KERNELS[name]
    for sizes in product(range(3), repeat=len(edges)):
        longest = max(sizes)
        if any(size == longest and size >= proof_shape(name, i)[1]
               for i, size in enumerate(sizes)):
            continue
        if any(left == right and size < 2 for (left, right), size in zip(edges, sizes)):
            continue
        direct = [edge for edge, size in zip(edges, sizes) if size == 0]
        if len(set(direct)) != len(direct):
            continue
        order, actual = expand(edges, sizes)
        if len(actual) == order * (order - 1) // 2:
            continue
        yield sizes, order, actual


def check_short(name, spanning_trees):
    tested = 0
    for sizes, order, actual in short_graphs(name):
        count, total = graph_moments(order, actual, spanning_trees)
        if (count, total) != moments(KERNELS[name], sizes, True):
            raise ValueError(("mismatch", name, sizes))
        for edge in distance_two_pairs(order, actual):
            more, larger = graph_moments(order, actual | {edge}, spanning_trees)
            if larger * count > total * more:
                break
        else:
            raise ValueError(("no improving distance-two insertion", name, sizes))
        tested += 1
    if tested != SHORT_CASES[name]:
        raise ValueError(("short case count", name, tested))
    return tested


def verify_model(name, spanning_trees):
    edges = KERNELS[name]
    term_counts = []
    corners = 0
    for index, edge in enumerate(edges):
        if edge in edges[:index]:
            continue
        terms, tests = check_long(name, index)
        term_counts.append(terms)
        corners += tests
    return term_counts, corners, check_short(name, spanning_trees)


def verify():
    import runpy
    from pathlib import Path

    reference = Path(__file__).resolve().parents[2] / "subtree-deletion" / "verify.py"
    spanning_trees = runpy.run_path(str(reference))["spanning_trees"]
    if KERNELS.keys() != SHORT_CASES.keys():
        raise ValueError("Kernel list differs from the case table")
    print("Cycle coefficients:", check_cycle())
    positions = 0
    corners = 0
    short = 0
    for name in KERNELS:
        terms, boundary, finite = verify_model(name, spanning_trees)
        positions += len(terms)
        corners += boundary
        short += finite
        print(f"{name}: terms {terms}, corners {boundary}, short cases {finite}")
    print(f"Passed: {positions} section types, {corners} corners, {short} short cases.")


if __name__ == "__main__":
    verify()
