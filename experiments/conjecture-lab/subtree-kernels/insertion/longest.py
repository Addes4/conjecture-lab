"""Test addition of a chord along a longest path between branch vertices."""

from math import comb

from kernel import KERNELS
from signs import add, gap, moments_poly, trim


def addition(name, index, offset, threshold):
    """Keep the variable tail in the old slot, appending only fixed sections."""
    edges = KERNELS[name]
    left, right = edges[index]
    extra = max(max(edge) for edge in edges) + 1
    original_sizes = [(0,)] * len(edges)
    original_sizes[index] = (threshold,)
    before = moments_poly(edges, original_sizes, True)
    after_edges = edges.copy()
    after_sizes = original_sizes.copy()
    if offset == 1:
        after_edges.append((left, extra))
        after_sizes.append(offset - 1)
        left = extra
        extra += 1
    after_edges[index] = (extra, right)
    after_sizes[index] = (threshold - 2 - offset,)
    # Parallel sections of sizes 0 and 1 form the shortcut and the old two steps.
    after_edges.extend([(left, extra), (left, extra)])
    after_sizes.extend([0, 1])
    after = moments_poly(after_edges, after_sizes, True)
    return gap(after, before)


def scale_other_sizes(poly, index, threshold):
    """Supply the powers of threshold + t from all unchosen sections."""
    result = {}
    for powers, value in poly.items():
        exponent = sum(powers) - powers[index]
        for degree in range(exponent + 1):
            key = list(powers)
            key[index] += degree
            add(result, tuple(key), value * comb(exponent, degree) * threshold ** (exponent - degree))
    return trim(result)


def clear_denominator(poly, variable, maximum):
    """The substitution z/(1+z) leaves each z^j times (1+z)^(maximum-j)."""
    expanded = {}
    for powers, value in poly.items():
        difference = maximum - powers[variable]
        for degree in range(difference + 1):
            key = list(powers)
            key[variable] += degree
            add(expanded, tuple(key), value * comb(difference, degree))
    return trim(expanded)


def longest_cone(poly, index, threshold):
    result = scale_other_sizes(poly, index, threshold)
    for variable in range(len(next(iter(poly)))):
        if variable != index:
            maximum = max(key[variable] for key in poly)
            result = clear_denominator(result, variable, maximum)
    return result
