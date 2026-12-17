"""Certificate of strict signs over whole nonnegative orthants."""

from thresholds.boundary import MODELS, compare, contraction_cases


# The paper reports these cardinalities separately from the signs.
EXPECTED = {
    "two-loops": (29, 8),
    "theta": (111, 108),
    "shared": (149, 180),
    "disjoint": (481, 864),
    "crossing": (637, 1536),
}


def certify(name):
    comparison = compare(name)
    variables = sum(isinstance(size, tuple) for size in MODELS[name])
    if min(comparison.values()) <= 0 or comparison.get((0,) * variables, 0) <= 0:
        raise ValueError(("comparison", name))
    cases = 0
    for sizes, index, numerator, denominator in contraction_cases(name):
        cases += 1
        zero = (0,) * sum(isinstance(size, tuple) for size in sizes)
        for powers in numerator.keys() | denominator.keys() | {zero}:
            coefficient = 2 * numerator.get(powers, 0) - denominator.get(powers, 0)
            if coefficient < 0 or (powers == zero and coefficient == 0):
                raise ValueError(("contraction", name, sizes, index, powers, coefficient))
    if (len(comparison), cases) != EXPECTED[name]:
        raise ValueError(("coverage", name, len(comparison), cases))
    return len(comparison), cases


def verify():
    if MODELS.keys() != EXPECTED.keys():
        raise ValueError("The list of kernels does not match the certificate table")
    total = 0
    for model in MODELS:
        terms, cases = certify(model)
        total += cases
        print(f"{model}: {terms} comparison terms, {cases} contraction cases")
    print(f"All {total} contraction cases have a strictly positive half-drop margin.")


if __name__ == "__main__":
    verify()
