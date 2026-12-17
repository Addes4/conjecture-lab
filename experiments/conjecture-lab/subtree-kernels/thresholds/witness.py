"""Independent two-hub count for the three-cycle-rank example."""

from fractions import Fraction
from math import comb

from kernel import KERNELS, moments


def times(first, second):
    count, total = first
    ways, extra = second
    return count * ways, total * ways + count * extra


def plus(*pairs):
    return sum(pair[0] for pair in pairs), sum(pair[1] for pair in pairs)


def long_path(size, trees):
    # Classify by the number of selected vertices on the interior.
    last = size if trees else size - 1
    cut = (sum(i + 1 for i in range(last + 1)),
           sum(i * (i + 1) for i in range(last + 1)))
    single = (size + 1, sum(range(size + 1)))
    free = (comb(size + 1, 2), comb(size + 2, 3))
    return free, single, (1, size), cut


def central_path(arm, detour, trees):
    """The two hubs bound a path on 2*arm+2 interior vertices with one detour."""
    size = 2 * arm + 2
    middle = arm + 1
    # The two consecutive middle vertices carry the detour.
    full = detour + 2 if trees else 1
    extensions = [0, 0]
    for missing in range(1, detour + 1):
        multiplicity = detour - missing + 1
        extensions[0] += multiplicity
        extensions[1] += multiplicity * (detour - missing)
    joined = plus(extensions, (full, full * detour))
    half = detour + 1, sum(range(detour + 1))
    extras = [(1, 0), half, joined]

    # Neither hub: an interval entirely in the detour or on the interior path.
    free = comb(detour + 1, 2), comb(detour + 2, 3)
    single = (1, 0)
    cut = (0, 0)
    for left in range(1, size + 1):
        for right in range(left, size + 1):
            marks = int(left <= middle <= right) + int(left <= middle + 1 <= right)
            width = right - left + 1
            free = plus(free, times((1, width), extras[marks]))
            if left == 1:
                single = plus(single, times((1, width), extras[marks]))
            # Both hubs but separated: omit exactly this nonempty interval.
            cut = plus(cut, times((1, size - width), extras[2 - marks]))

    intact = times((1, size), joined)
    if trees:
        # All central vertices used: break an ordinary edge, or separate the
        # middle pair by omitting their edge and breaking the detour.
        separated = plus(extensions, (detour + 1, detour * (detour + 1)))
        cut = plus(cut, times((size, 0), intact), times((1, size), separated))
    return free, single, intact, cut


def two_hubs(length, arm, detour, trees):
    free, prefix, whole, split = long_path(length, trees)
    middle, half, linked, broken = central_path(arm, detour, trees)
    neither = plus(free, free, middle)
    one = times((2, 2), times(half, times(prefix, prefix)))
    if trees:
        both = plus(times(linked, times(split, split)),
                    times((2, 0), times(broken, times(whole, split))))
    else:
        any_long = plus(whole, split)
        at_least_one = plus(times(whole, any_long), times(split, whole))
        both = plus(times(linked, times(any_long, any_long)), times(broken, at_least_one))
    return plus(neither, one, times((1, 2), both))


def checked_counts(length, arm, detour):
    sizes = (0, detour, length, length, arm, arm)
    results = {}
    for trees in (False, True):
        answer = two_hubs(length, arm, detour, trees)
        if answer != moments(KERNELS["doubled-square"], sizes, trees):
            raise ValueError((sizes, trees, answer))
        results[trees] = answer
    print(f"{sum(sizes) + 4} vertices: sets {results[False]}, trees {results[True]}")
    return results[False], results[True]


def check_positive_gap(label, higher, lower):
    high_count, high_sum = higher
    low_count, low_sum = lower
    difference = high_sum * low_count - low_sum * high_count
    if high_count <= 0 or low_count <= 0 or difference <= 0:
        raise ValueError(f"{label}: expected a strictly positive gap, got {higher} vs {lower}")
    print(label, Fraction(difference, high_count * low_count))


def three_chords():
    """Recount the earlier Hamiltonian example as a nine-section kernel."""
    ring = [(index, (index + 1) % 6) for index in range(6)]
    edges = ring + [(0, 1), (2, 3), (4, 5)]
    before = (50, 623, 2, 623, 50, 3748, 0, 0, 0)
    after = (50, 623, 1, 623, 50, 3748, 0, 0, 0)
    sets = moments(edges, before, False)
    trees = moments(edges, before, True)
    contracted = moments(edges, after, True)
    if (sets, trees, contracted) != (
        (48959971376256, 189853873988732906),
        (92201178532132, 357483736561704462),
        (52983573979951, 205555206898873251),
    ):
        raise ValueError("Counts differ from the published three-chord example")
    check_positive_gap("5102 vertices: av - mu", sets, trees)
    check_positive_gap("5102 vertices: mu after contraction - mu", contracted, trees)


def verify():
    small_sets, small_trees = checked_counts(600, 100, 1)
    sets, trees = checked_counts(1500, 250, 2)
    _, contracted_trees = checked_counts(1500, 250, 1)
    if (sets, trees, contracted_trees) != (
        (5785296700290, 14752495749687126),
        (10047585056849, 25619759064882928),
        (5803159085809, 14805262138742965),
    ):
        raise ValueError("Counts differ from the rank-three witness table")
    check_positive_gap("1405 vertices: av - mu", small_sets, small_trees)
    check_positive_gap("3506 vertices: av - mu", sets, trees)
    check_positive_gap("3506 vertices: mu after contraction - mu", contracted_trees, trees)
    three_chords()


if __name__ == "__main__":
    verify()
