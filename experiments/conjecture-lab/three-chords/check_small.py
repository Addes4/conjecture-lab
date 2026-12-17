"""Enumerate vertex sets and edge sets on tiny graphs without section formulas."""

from itertools import combinations

from verify import moments


def outer_cycle(lengths):
    order = sum(lengths) + 6
    edges = [(vertex, (vertex + 1) % order) for vertex in range(order)]
    start = 0
    for index, length in enumerate(lengths):
        end = start + length + 1
        if index % 2 == 0:
            edges.append((start, end))
        start = end
    return order, edges


def connected(vertices, edges):
    neighbours = {vertex: [] for vertex in vertices}
    for left, right in edges:
        if left in vertices and right in vertices:
            neighbours[left].append(right)
            neighbours[right].append(left)
    visited = set()
    pending = [min(vertices)]
    while pending:
        vertex = pending.pop()
        if vertex not in visited:
            visited.add(vertex)
            pending.extend(neighbours[vertex])
    return visited == vertices


def direct(lengths):
    order, edges = outer_cycle(lengths)
    sets = 0
    set_sum = 0
    for size in range(1, order + 1):
        for selection in combinations(range(order), size):
            if connected(set(selection), edges):
                sets += 1
                set_sum += size

    trees = order
    tree_sum = order
    for size in range(1, order):
        for selection in combinations(edges, size):
            vertices = {vertex for edge in selection for vertex in edge}
            if len(vertices) == size + 1 and connected(vertices, selection):
                trees += 1
                tree_sum += len(vertices)
    return (sets, set_sum), (trees, tree_sum)


if __name__ == "__main__":
    for example in [(1, 0, 1, 0, 1, 0), (1, 0, 2, 0, 1, 2), (2, 0, 1, 1, 1, 0)]:
        result = direct(example)
        if result != (moments(example, False), moments(example, True)):
            raise ValueError((example, result))
        print(example, result)
