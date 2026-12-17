"""Sign certificates on the boundary below the two reversal examples."""

from itertools import product

from kernel import KERNELS
from signs import gap, moments_poly, multiply


# An integer specifies a fixed size. A one-tuple (a,) means a + x for x >= 0.
# Apart from the specified chords, the remaining sections trace a spanning cycle.
MODELS = {
    "two-loops": [(2,), (2,)],
    "theta": [(0,), (1,), (1,)],
    "shared": [0, (1,), 0, (1,), (0,)],
    "disjoint": [0, (1,), 0, (1,), (0,), (0,)],
    "crossing": [0, (0,), (0,), (0,), (0,), 0],
}
NAMES = {
    "two-loops": "two-loops",
    "theta": "theta",
    "shared": "doubled-triangle",
    "disjoint": "doubled-square",
    "crossing": "complete-four",
}


def split_sizes(minimum):
    """Partition at all exceptional lengths for a simple edge contraction."""
    if isinstance(minimum, int):
        return [minimum]
    base, = minimum
    return [*range(base, 3), (3,)]


def contract(edges, sizes, chosen):
    """Perform one contraction, suppressing duplicate graph edges, not paths."""
    left, right = edges[chosen]
    chosen_size = sizes[chosen]
    direct = chosen_size == 0
    new_edges = []
    new_sizes = []
    direct_edges = set()
    new_vertex = max(max(pair) for pair in edges) + 1
    for index, ((first, second), size) in enumerate(zip(edges, sizes, strict=True)):
        if direct:
            if index == chosen:
                continue
            if first == right:
                first = left
            if second == right:
                second = left
        elif index == chosen:
            if isinstance(size, tuple):
                size = (size[0] - 1,)
            else:
                size -= 1
        if first == second and size == 1:
            # A cycle with two parallel edges simplifies to a pendant edge.
            second = new_vertex
            new_vertex += 1
            size = 0
        edge = tuple(sorted((first, second)))
        if size == 0:
            if first == second or edge in direct_edges:
                continue
            direct_edges.add(edge)
        new_edges.append(edge)
        new_sizes.append(size)
    return new_edges, new_sizes


def contraction_cases(name):
    edges = KERNELS[NAMES[name]]
    for sizes in product(*(split_sizes(item) for item in MODELS[name])):
        original = moments_poly(edges, sizes, True)
        for index in range(len(edges)):
            reduced = contract(edges, sizes, index)
            other = moments_poly(*reduced, True)
            numerator = gap(original, other)
            denominator = multiply(original[0], other[0])
            yield sizes, index, numerator, denominator


def compare(name):
    edges = KERNELS[NAMES[name]]
    sizes = MODELS[name]
    trees = moments_poly(edges, sizes, True)
    supports = moments_poly(edges, sizes, False)
    return gap(trees, supports)
