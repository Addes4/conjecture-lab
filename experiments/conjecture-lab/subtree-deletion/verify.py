"""Exact checks of the finite examples in Deleting edges and mean subtree order."""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def spanning_trees(vertices, edges):
    """Matrix-tree theorem, with integer elimination on a Laplacian minor."""
    if len(vertices) == 1:
        return 1
    order = len(vertices) - 1
    positions = {vertex: index for index, vertex in enumerate(vertices)}
    minor = [[0] * order for _ in range(order)]
    for left, right in edges:
        if left not in positions or right not in positions:
            continue
        first = positions[left]
        second = positions[right]
        if first < order:
            minor[first][first] += 1
        if second < order:
            minor[second][second] += 1
        if first < order and second < order:
            minor[first][second] -= 1
            minor[second][first] -= 1

    return determinant(minor)


def determinant(minor):
    """Bareiss elimination. A nonsingular Laplacian minor is positive definite."""
    previous = 1
    size = len(minor)
    for index in range(size - 1):
        pivot = minor[index][index]
        if pivot == 0:
            return 0
        for row in range(index + 1, size):
            for column in range(index + 1, size):
                value = pivot * minor[row][column] - minor[row][index] * minor[index][column]
                minor[row][column] = value // previous
        previous = pivot
    return minor[-1][-1]


def supports():
    """Permuting the three new vertices of each group preserves both deletions."""
    for mask in range(1, 1 << 8):
        old = [vertex for vertex in range(8) if mask & (1 << vertex)]
        sizes = []
        for group in range(4):
            if 2 * group in old or 2 * group + 1 in old:
                sizes.append(range(4))
            else:
                # Without either neighbour any selected new vertex is isolated.
                sizes.append(range(1))
        for selection in product(*sizes):
            vertices = old.copy()
            multiplicity = 1
            for group, count in enumerate(selection):
                start = 8 + 3 * group
                vertices.extend(range(start, start + count))
                multiplicity *= comb(3, count)
            yield vertices, multiplicity


def moments(deletion):
    edges = set(combinations(range(8), 2))
    if deletion is not None:
        edges.remove(deletion)
    for vertex in range(8, 20):
        first = 2 * ((vertex - 8) // 3)
        edges.add((first, vertex))
        edges.add((first + 1, vertex))

    # Supports missing the entire clique contribute just the new singletons.
    count = 12
    total = 12
    for vertices, multiplicity in supports():
        trees = multiplicity * spanning_trees(vertices, edges)
        count += trees
        total += trees * len(vertices)
    return count, total


def check_small():
    expected = {
        None: (388057147388, 6233354298368),
        (0, 1): (312154544861, 5016613424336),
        (0, 2): (302299262533, 4855933523344),
    }
    means = {}
    for deletion, reference in expected.items():
        count, total = moments(deletion)
        if (count, total) != reference:
            raise ValueError((deletion, count, total))
        print(f"Delete {deletion}: {count} trees, order sum {total}")
        means[deletion] = Fraction(total, count)
    if min(means[0, 1], means[0, 2]) <= means[None]:
        raise ValueError("A clique-edge deletion did not raise the mean")
    print("20 vertices: all 28 clique deletions raise the mean")


def check_bounds():
    group_size = 64
    group_additions = group_size**2
    original = group_size**3
    added = group_size**4
    order = original + added
    ratio = Fraction(group_size, group_size + 1)
    error = original * ratio ** (group_additions - group_size + 1)
    error += Fraction(added, 2**group_additions)
    margin = Fraction(
        group_additions * group_size,
        9 * (group_size + 1) ** 2 * (original + group_additions) ** 2,
    )
    if not 3 * order * error < Fraction(1, 10**13) < Fraction(1, 10**11) < margin:
        raise ValueError("The claimed rational bounds failed")
    old_edges = comb(original, 2)
    all_edges = old_edges + group_size * added
    print(f"t=64: bounds pass; {old_edges} of {all_edges} edges are in the clique")


if __name__ == "__main__":
    check_bounds()
    check_small()
