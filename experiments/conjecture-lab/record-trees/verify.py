from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import factorial


def root(*children):
    return tuple(sorted(children))


def add(first, second):
    result = Counter(first)
    result.update(second)
    return result


def multiply(first, second):
    result = Counter()
    for (degree, power), value in first.items():
        for (other_degree, other_power), other_value in second.items():
            result[degree + other_degree, power + other_power] += value * other_value
    return result


def shift(poly, x_power, y_power):
    return {(k + x_power, j + y_power): value for (k, j), value in poly.items() if value}


@cache
def root_cluster(tree):
    included = {(1, 1): 1}
    for child in tree:
        included = multiply(included, root_cluster(child))
    return add(included, {(0, 0): 1, (0, 1): -1})


@cache
def contributions(tree):
    included = {(k, j): value for (k, j), value in root_cluster(tree).items() if k > 0}
    for child in tree:
        included = add(included, shift(contributions(child), 0, 1))
    return included


def integrate(poly, extra_depth=0):
    result = Counter()
    for (k, j), value in poly.items():
        if k and value:
            result[k] += Fraction(value, j + extra_depth)
    return result


def expectation(forest):
    result = Counter()
    for tree in forest:
        result = add(result, integrate(contributions(tree)))
    return result


def forest_cluster(forest):
    product = {(0, 0): 1}
    for tree in forest:
        product = multiply(product, root_cluster(tree))
    return product


def forest_marks(forest):
    marked = Counter()
    for tree in forest:
        marked = add(marked, contributions(tree))
    return marked


def check_forest_identity():
    leaf = root()
    path = root(leaf)
    long_path = root(path)
    first = root(long_path, root(leaf, path), root(leaf, long_path))
    second = root(root(leaf, leaf), root(path, path), root(long_path))
    assert first != second
    assert sum(size(tree) for tree in first) == sum(size(tree) for tree in second) == 12
    assert forest_marks(first) == forest_marks(second)
    difference = Counter(forest_cluster(first))
    difference.subtract(forest_cluster(second))
    target = {(4, 4): 1}
    for factor in [{(0, 0): 1, (0, 1): -1}] * 2 + [{(1, 1): 1, (0, 1): -1}] * 3:
        target = multiply(target, factor)
    target = multiply(target, {(0, 0): 1, (1, 1): 1})
    assert difference == target
    assert expectation((first,)) != expectation((second,))
    print("bivariate marked forest collision and graft distinction:", 12)


def all_permutations(tree):
    parents = []

    def visit(subtree, parent):
        index = len(parents)
        parents.append(parent)
        for child in subtree:
            visit(child, index)

    visit(tree, -1)
    n = len(parents)
    counts = Counter()
    for labels in permutations(range(n)):
        leader = [0]
        for vertex in range(1, n):
            previous = leader[parents[vertex]]
            leader.append(max(previous, vertex, key=labels.__getitem__))
        counts.update(Counter(leader).values())
    return Counter({k: Fraction(value, factorial(n)) for k, value in counts.items()})


@cache
def size(tree):
    return 1 + sum(size(child) for child in tree)


@cache
def degrees(tree):
    return [(0, len(tree))] + [(depth + 1, degree)
                              for child in tree for depth, degree in degrees(child)]


def surplus(depth, degree):
    integral = Fraction(factorial(depth) * factorial(degree), factorial(depth + degree + 1))
    return integral - Fraction(1, depth + 1) + Fraction(degree, depth + 2)


def check_singletons(tree, values, stem):
    branches = sorted((depth, degree) for depth, degree in degrees(tree) if degree > 1)
    leaves = sum(degree == 0 for _, degree in degrees(tree))
    n = size(tree)
    if n > 1:
        assert values[n - 1] == Fraction(leaves, n * (n - 1)) + Fraction(stem > 0, n)
    assert values[1] == 1 + sum(surplus(*branch) for branch in branches)
    if leaves >= 2:
        maximum = 1 + surplus(stem, leaves)
        assert (values[1] == maximum) == (len(branches) == 1)
        assert values[1] <= maximum
    if len(branches) > 1:
        runner_up = 1 + surplus(stem, leaves - 1) + surplus(stem + 1, 2)
        assert values[1] <= runner_up
        assert (values[1] == runner_up) == (branches == [(stem, leaves - 1), (stem + 1, 2)])


def check_family(maximum):
    first = root(root(root()))
    second = root(root(), root())
    for step in range(maximum + 1):
        n = 4 * 2**step - 2
        assert first != second
        assert sum(size(tree) for tree in first) == sum(size(tree) for tree in second) == n
        difference = expectation(first)
        difference.subtract(expectation(second))
        scale = Fraction(factorial(step)**2, 2 * factorial(2 * step + 1))
        assert {k: value for k, value in difference.items() if value} == {1: -2 * scale, 2: scale}
        if step == 1:
            assert all_permutations(first[0]) == expectation(first)
            assert all_permutations(second[0]) == expectation(second)
        print("near pair", step, n, "difference at 2:", scale)
        first, second = root(root(*first, second)), root(root(*second, first))


def generate(maximum):
    by_order = [[] for _ in range(maximum + 1)]
    all_trees = []

    def partitions(total, least):
        if not total:
            yield ()
        else:
            for index in range(least, len(all_trees)):
                tree = all_trees[index]
                if size(tree) > total:
                    break
                for more in partitions(total - size(tree), index):
                    yield (tree,) + more

    for n in range(1, maximum + 1):
        by_order[n] = [root(*trees) for trees in partitions(n - 1, 0)]
        all_trees.extend(by_order[n])
    return by_order


def extract(values):
    n = max(values)
    depth = 0
    while n - depth >= 2:
        known = Counter({n - depth: Fraction(1, n)})
        for k in range(n - 1, 0, -1):
            residual = values[k]
            if k <= depth:
                residual -= Fraction(1, k) - Fraction(1, depth + 1)
            residual -= sum(known[j] for j in range(max(1, k - depth + 1), k + 1))
            scaled = residual * (k + depth + 1)
            if k > depth:
                multiplicity = (scaled.numerator - 1) // scaled.denominator
            else:
                assert scaled.denominator == 1
                multiplicity = int(scaled)
            if multiplicity:
                if k != n - depth - 1:
                    return depth, k, multiplicity
                depth += 1
                break
            if k > depth:
                known[k - depth] = residual
        else:
            raise AssertionError("no branch detected")
    return depth, 0, 0


def check_extraction(maximum):
    count = 0
    for group in generate(maximum):
        for tree in group:
            count += 1
            n = size(tree)
            body = tree
            depth = 0
            while len(body) == 1:
                depth += 1
                body = body[0]
            sizes = [size(branch) for branch in body]
            largest = max(sizes, default=0)
            target = (depth, largest, sizes.count(largest))
            values = expectation((tree,))
            check_singletons(tree, values, depth)
            result = extract(values)
            assert result == target, (tree, result, target)
            for extra in range(5):
                at_root = integrate(root_cluster(tree), extra)
                assert at_root[n] == Fraction(1, n + extra)
                for k in range(1, n):
                    assert 0 < at_root[k] <= Fraction(1, k + 2 * extra + 1)
    print("extraction, singleton extrema, and root bounds through", maximum, "checked", count)


if __name__ == "__main__":
    check_family(4)
    check_forest_identity()
    check_extraction(12)
