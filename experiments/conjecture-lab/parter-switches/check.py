"""Exact checks for the edge-addition examples. Standard library only."""

from fractions import Fraction
from itertools import product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def determinant(matrix):
    """Fraction-free elimination, including row swaps for zero pivots."""
    rows = [row[:] for row in matrix]
    order = len(rows)
    previous = 1
    sign = 1
    for col in range(order - 1):
        if not rows[col][col]:
            swap = next((i for i in range(col + 1, order) if rows[i][col]), None)
            if swap is None:
                return 0
            rows[col], rows[swap] = rows[swap], rows[col]
            sign = -sign
        pivot = rows[col][col]
        for i in range(col + 1, order):
            for j in range(col + 1, order):
                numerator = pivot * rows[i][j] - rows[i][col] * rows[col][j]
                rows[i][j], remainder = divmod(numerator, previous)
                require(remainder == 0, "non-exact elimination")
        previous = pivot
    return sign * rows[-1][-1]


def principal_minors(matrix):
    for vertex in range(len(matrix)):
        minor = [row[:vertex] + row[vertex + 1:]
                 for i, row in enumerate(matrix) if i != vertex]
        yield determinant(minor)


def build(sizes, selected, connectors=True, spacing=0):
    """Number the two hubs of each pair consecutively, then its path vertices.

    For a mixed selection the graph is valid, but no matrix witness is proposed.
    """
    require(connectors or len(sizes) == 1, "several rings require connectors")
    entries = {}
    ports = []
    switches = []
    order = 0
    for size in sizes:
        first = len(switches)
        scale = 3
        if all(selected[first:first + size]):
            scale = 4
        pairs = []
        pair_count = size + 2 if connectors else size
        for index in range(pair_count):
            marked = index < size
            for position in range(spacing + 1):
                left, right = order, order + 1
                order += 2
                pairs.append((left, right))
                if marked and position == 0:
                    entries[left, left] = entries[right, right] = 3
                    if selected[len(switches)]:
                        entries[left, right] = -1
                    switches.append((left, right))
                    for _ in range(3):
                        entries[order, order] = 1
                        entries[left, order] = entries[right, order] = 1
                        order += 1
                else:
                    entries[left, right] = -scale
        require(len(pairs) >= 2, "the hub cycle needs at least two pairs")
        for i, (left, _) in enumerate(pairs):
            entries[pairs[i - 1][1], left] = scale if i else scale - 2
        if connectors:
            first_port = size * (spacing + 1)
            ports.append((pairs[first_port][0], pairs[first_port + spacing + 1][0]))
    if len(ports) > 1:
        for i, (start, _) in enumerate(ports):
            entries[ports[i - 1][1], start] = 1
    matrix = [[0] * order for _ in range(order)]
    for (left, right), value in entries.items():
        matrix[left][right] = matrix[right][left] = value
    return matrix, switches


def support(matrix):
    return [{j for j, weight in enumerate(row) if weight and i != j}
            for i, row in enumerate(matrix)]


def check_connected_after_deletion(graph):
    for removed in range(len(graph)):
        seen = {removed}
        pending = [1 if removed == 0 else 0]
        while pending:
            vertex = pending.pop()
            if vertex not in seen:
                seen.add(vertex)
                pending.extend(graph[vertex] - seen)
        require(len(seen) == len(graph), "cut vertex or disconnected graph")


def forced_zero(graph, switches):
    """Use only the graph and the proved half-weight rule, not the proposed matrix."""
    weights = {}
    present = set()
    for left, right in switches:
        middle = graph[left] & graph[right]
        require(len(middle) == 3, "expected three common neighbours")
        for vertex in middle:
            require(graph[vertex] == {left, right}, "extra neighbour on a two-edge path")
            for hub in (left, right):
                weights[frozenset((vertex, hub))] = Fraction(1, 2)
        if right in graph[left]:
            present.add(frozenset((left, right)))

    # Each vertex has incident weight sum one. Infer the last unknown where possible.
    changed = True
    while changed:
        changed = False
        for vertex, neighbours in enumerate(graph):
            edges = {frozenset((vertex, other)) for other in neighbours}
            unknown = edges - weights.keys()
            if len(unknown) == 1:
                edge = unknown.pop()
                weights[edge] = 1 - sum(weights[item] for item in edges if item != edge)
                changed = True
    return any(weights.get(edge) == 0 for edge in present)


def check_family(sizes, connectors=True, spacing=0):
    count = sum(sizes)
    base, switches = build(sizes, [False] * count, connectors, spacing)
    original = support(base)
    require(len({v for pair in switches for v in pair}) == 2 * count, "edges overlap")
    successes = 0
    failures = 0
    for selected in product((False, True), repeat=count):
        matrix, pairs = build(sizes, selected, connectors, spacing)
        graph = support(matrix)
        expected = [row.copy() for row in original]
        for (left, right), active in zip(switches, selected):
            require(right not in original[left], "optional edge already present")
            if active:
                expected[left].add(right)
                expected[right].add(left)
        require(graph == expected and pairs == switches, "wrong support")
        require(max(map(len, graph)) <= 5, "degree bound")
        check_connected_after_deletion(graph)
        blocked = forced_zero(graph, switches)
        groups = []
        start = 0
        for size in sizes:
            groups.append(selected[start:start + size])
            start += size
        mixed = any(len(set(group)) > 1 for group in groups)
        require(blocked == mixed, "weight obstruction disagrees with class rule")
        if blocked:
            failures += 1
        else:
            require(determinant(matrix) != 0, "singular witness")
            require(not any(principal_minors(matrix)), "nonzero principal cofactor")
            successes += 1
    print(f"classes={sizes} vertices={len(base)} witnessed={successes} obstructed={failures}")


if __name__ == "__main__":
    for full, expected in [(False, 36), (True, 64)]:
        witness, _ = build((2,), [full, full], connectors=False)
        require(determinant(witness) == expected, "ten-vertex determinant")
    check_family((2,), connectors=False)
    check_family((3,), connectors=False)
    check_family((4,), connectors=False, spacing=1)
    check_family((1,))
    check_family((2, 1))
    check_family((2, 1, 2))
