"""Check the short cases by edge subsets and sample the shortcut polynomials."""

from itertools import combinations

from insertion.addition import SHORT_CASES, proof_shape, short_graphs
from insertion.longest import addition
from kernel import KERNELS, expand
from signs import evaluate


def is_tree(edges):
    vertices = {vertex for edge in edges for vertex in edge}
    if len(vertices) != len(edges) + 1:
        return False
    reached = {edges[0][0]}
    while True:
        previous = len(reached)
        for left, right in edges:
            if left in reached or right in reached:
                reached.update((left, right))
        if len(reached) == previous:
            return reached == vertices


def by_edges(order, graph, required=()):
    """Every nonsingleton tree determines its vertices from its edges."""
    count = 0
    total = 0
    if not required:
        count = order
        total = order
    others = sorted(graph.difference(required))
    for size in range(max(1, len(required)), order):
        for selection in combinations(others, size - len(required)):
            if is_tree(required + selection):
                count += 1
                total += size + 1
    return count, total


def shortcuts(order, graph):
    """Generate candidate edges by walking from the shared neighbour."""
    found = set()
    for middle in range(order):
        neighbours = []
        for first, last in graph:
            if first == middle:
                neighbours.append(last)
            if last == middle:
                neighbours.append(first)
        found.update(combinations(sorted(neighbours), 2))
    return sorted(found - graph, reverse=True)


def audit_short(name):
    tested = 0
    for sizes, order, graph in short_graphs(name):
        count, total = by_edges(order, graph)
        for edge in shortcuts(order, graph):
            more, larger = by_edges(order, graph | {edge})
            if larger * count > total * more:
                break
        else:
            raise ValueError(("no improving shortcut", name, sizes))
        tested += 1
    if tested != SHORT_CASES[name]:
        raise ValueError(("coverage", name, tested))
    return tested


def audit_section(name, index):
    """One simple subdivision per orientation, with the chosen size at threshold."""
    edges = KERNELS[name]
    offset, threshold = proof_shape(name, index)
    sizes = [2 if left == right else 1 for left, right in edges]
    sizes[index] = threshold
    order, graph = expand(edges, sizes)
    first_new = max(max(edge) for edge in edges) + 1 + sum(sizes[:index])
    path = [edges[index][0], *range(first_new, first_new + threshold), edges[index][1]]
    left, middle, right = path[offset:offset + 3]
    edge = tuple(sorted((left, right)))
    if edge not in shortcuts(order, graph):
        raise ValueError(("not at distance two", name, index))
    required = (tuple(sorted((left, middle))), tuple(sorted((middle, right))))
    count, total = by_edges(order, graph)
    marked, marked_sum = by_edges(order, graph, required)
    new_count, new_total = by_edges(order, graph | {edge})
    # Each tree using both old steps produces three new trees. One loses a vertex.
    if (new_count - count, new_total - total) != (3 * marked, 3 * marked_sum - marked):
        raise ValueError(("three lifts", name, index))
    sizes[index] -= threshold
    expected = new_total * count - total * new_count
    polynomial = addition(name, index, offset, threshold)
    scale = 6 ** (2 * len(edges) + 2 + offset)
    if expected <= 0 or evaluate(polynomial, sizes) != expected * scale:
        raise ValueError(("polynomial mismatch", name, index))


def verify():
    short = 0
    sections = 0
    for name, edges in KERNELS.items():
        short += audit_short(name)
        for index, edge in enumerate(edges):
            if edge not in edges[:index]:
                audit_section(name, index)
                sections += 1
    print(f"Edge subsets passed: {short} short cases and {sections} section samples.")


if __name__ == "__main__":
    verify()
