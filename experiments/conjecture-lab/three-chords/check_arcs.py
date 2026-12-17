"""Independent count by intervals on the inner 8t-cycle, not terminal runs."""

from itertools import product

from verify import moments


def attached(size, trees):
    """Lists of order increments for zero, one and two selected endpoints."""
    extensions = [0]
    one_side = list(range(size + 1))
    connected = []
    separated = []
    for left in range(size + 1):
        for right in range(size + 1 - left):
            separated.append(left + right)
            if left + right < size:
                connected.append(left + right)
    if trees:
        connected.extend([size] * (size + 2))
    else:
        connected.append(size)
    return [(len(row), sum(row)) for row in (extensions, one_side, connected, separated)]


def profiles(sizes, trees):
    tables = [attached(size, trees) for size in sizes]
    choices = {}
    for state in product(range(4), repeat=3):
        ways = 1
        total = 0
        for index, kind in enumerate(state):
            count, extra = tables[index][kind]
            total = total * count + ways * extra
            ways *= count
        choices[state] = ways, total
    return choices


def proper_arcs(scale, choices):
    length = 8 * scale
    count = 0
    total = 0
    for start in range(length):
        # Between successive marks, extensions do not change. Sum the arc sizes.
        events = []
        for index, mark in enumerate((0, scale, 2 * scale)):
            for endpoint in (mark, mark + 1):
                events.append(((endpoint - start) % length + 1, index))
        state = [0, 0, 0]
        previous = 1
        for limit, index in sorted(events) + [(length, None)]:
            number = limit - previous
            orders = (previous + limit - 1) * number // 2
            ways, extra = choices[tuple(state)]
            count += number * ways
            total += orders * ways + number * extra
            if index is not None:
                state[index] += 1
            previous = limit
    return count, total


def arc_moments(scale, anchor, middle, trees):
    length = 8 * scale
    sizes = [anchor, middle, anchor]
    choices = profiles(sizes, trees)
    count, total = proper_arcs(scale, choices)
    for size in sizes:
        for width in range(1, size + 1):
            count += size + 1 - width
            total += width * (size + 1 - width)

    # With every inner vertex present a tree has one break, a support none.
    ways, extra = choices[2, 2, 2]
    multiplier = length - 3 if trees else 1
    count += multiplier * ways
    total += multiplier * (length * ways + extra)
    if trees:
        for index in range(3):
            state = [2, 2, 2]
            state[index] = 3
            ways, extra = choices[tuple(state)]
            count += ways
            total += length * ways + extra
    return count, total


def check():
    cases = [(2, 1, 2), (5, 4, 3), (215, 40, 1), (625, 50, 2), (625, 50, 1)]
    for scale, anchor, middle in cases:
        short = scale - 2
        lengths = (anchor, short, middle, short, anchor, 6 * scale - 2)
        for trees in (False, True):
            direct = arc_moments(scale, anchor, middle, trees)
            if direct != moments(lengths, trees):
                raise ValueError((lengths, trees, direct))
    print("Inner-cycle intervals and six-endpoint counts agree in all five cases.")


if __name__ == "__main__":
    check()
