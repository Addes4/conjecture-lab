"""Exact change of sign for the end shortcut on the looped triangle."""

from kernel import KERNELS, moments


# Ascending powers of x = m - 3, in the factorization of 64 times the gain numerator.
COEFFICIENTS = (2167648, 3955648, 2996528, 1210616, 276868, 34289, 1761, -33, -5)


def polynomial(length):
    result = 0
    for coefficient in reversed(COEFFICIENTS):
        result = result * (length - 3) + coefficient
    return result


def graph_counts(length):
    size = length - 1
    original = moments(KERNELS["triangle-loop"], [size, length, size, size, size], True)
    # Terminal 3 is the second interior vertex on the path from 0 to 1.
    ends = [(0, 0), (3, 1), (0, 2), (1, 2), (1, 2), (0, 3), (0, 3)]
    joined = moments(ends, [size, length - 2, size, size, size, 0, 1], True)
    return original, joined


def check_illustration():
    # Keep the first edge of section 01, then add the inward shortcut.
    edges = [(0, 0), (3, 1), (0, 2), (1, 2), (1, 2), (0, 4), (4, 3), (4, 3)]
    inward = moments(edges, [27, 25, 27, 27, 27, 0, 0, 1], True)
    before, end = graph_counts(28)
    if (before, end, inward) != (
        (363356518, 40167489768),
        (1392956278, 153983354420),
        (1366323484, 151160351727),
    ):
        raise ValueError("Mismatch on the 139-vertex illustration")
    print("139 vertices (original, end, inward):", before, end, inward)


def verify():
    # Five variable sections give degree <= 10 for counts and <= 11 for sums.
    # Thus agreement at 22 points proves the degree <= 21 identity.
    for length in range(3, 25):
        (count, total), (new_count, new_total) = graph_counts(length)
        numerator = new_total * count - total * new_count
        expected = length ** 3 * (length + 1) * polynomial(length)
        if 64 * numerator != expected:
            raise ValueError(("polynomial identity", length))
    if min(COEFFICIENTS[:7]) <= 0 or max(COEFFICIENTS[7:]) >= 0:
        raise ValueError("Unexpected coefficient signs")
    for length, sign in [(27, 1), (28, -1)]:
        (count, total), (new_count, new_total) = graph_counts(length)
        numerator = new_total * count - total * new_count
        if sign * numerator <= 0 or sign * polynomial(length) <= 0:
            raise ValueError(("transition", length))
        print(f"m={length}: gain numerator {numerator}, H(m-3)={polynomial(length)}")
    check_illustration()


if __name__ == "__main__":
    verify()
