"""Small, direct vertex-subset tests of path formulas and simple contractions."""

from itertools import combinations
from pathlib import Path
import runpy

from kernel import KERNELS, expand
from signs import evaluate, moments_poly
from thresholds.boundary import MODELS, NAMES, contract


def direct(vertices, edges, spanning_trees):
    count = total = supports = support_sum = 0
    for size in range(1, len(vertices) + 1):
        for selection in combinations(vertices, size):
            number = spanning_trees(selection, edges)
            if number:
                count += number
                total += number * size
                supports += 1
                support_sum += size
    return (supports, support_sum), (count, total)


def check(edges, sizes, trees, expected):
    polynomials = moments_poly(edges, sizes, trees)
    point = [1 for size in sizes if isinstance(size, tuple)]
    scaled = tuple(evaluate(poly, point) for poly in polynomials)
    if scaled != tuple(value * 6 ** len(edges) for value in expected):
        raise ValueError((edges, sizes, trees, expected, scaled))


def verify(spanning_trees):
    count = 0
    for name, bounds in MODELS.items():
        edges = KERNELS[NAMES[name]]
        minimal = [size[0] if isinstance(size, tuple) else size for size in bounds]
        for step in [0, 1]:
            actual = [base + step * int(isinstance(item, tuple))
                      for base, item in zip(minimal, bounds)]
            order, graph = expand(edges, actual)
            supports, trees = direct(range(order), graph, spanning_trees)
            parameters = bounds if step else actual
            check(edges, parameters, False, supports)
            check(edges, parameters, True, trees)
            next_vertex = max(max(edge) for edge in edges) + 1
            for index, (first, last) in enumerate(edges):
                second = last
                if actual[index]:
                    second = next_vertex
                next_vertex += actual[index]
                reduced = set()
                for left, right in graph:
                    if left == second:
                        left = first
                    if right == second:
                        right = first
                    if left != right:
                        reduced.add(tuple(sorted((left, right))))
                remaining = sorted(set(range(order)) - {second})
                _, expected = direct(remaining, reduced, spanning_trees)
                check(*contract(edges, actual, index), True, expected)
                count += 1
    return count


if __name__ == "__main__":
    reference = Path(__file__).resolve().parents[2] / "subtree-deletion" / "verify.py"
    print("Direct checks of contractions:", verify(runpy.run_path(str(reference))["spanning_trees"]))
