from functools import cache
from collections import Counter, defaultdict
from math import comb, factorial
from itertools import combinations_with_replacement, product


@cache
def order(forest):
    return sum(1 + order(child) for child in forest)


def union(*forests):
    return tuple(sorted(sum(forests, ())))


@cache
def forests(size):
    if size == 0:
        return ((),)
    result = []
    for child_size in range(size):
        for child in forests(child_size):
            for rest in forests(size - child_size - 1):
                if rest and child > rest[0]:
                    continue
                result.append((child,) + rest)
    return tuple(result)


def add(left, right):
    result = Counter(left)
    result.update(right)
    return result


def sub(left, right):
    result = Counter(left)
    result.subtract(right)
    return Counter({key: value for key, value in result.items() if value})


def shift(poly, dx, dy):
    return {(i + dx, j + dy): coeff for (i, j), coeff in poly.items()}


def mult(left, right):
    result = Counter()
    for (i, j), a in left.items():
        for (k, l), b in right.items():
            result[i+k, j+l] += a * b
    return result


@cache
def basic(forest):
    if not forest:
        return {(0, 0): 1}
    first = add(shift(basic(forest[0]), 1, 0), {(0, 1): 1})
    return mult(first, basic(forest[1:]))


@cache
def powers(forest):
    if not forest:
        return {(0, 0): 1}
    first = add(shift(powers(forest[0]), 1, 1), {(0, 0): 1, (0, 1): -1})
    return mult(first, powers(forest[1:]))


@cache
def marked(forest):
    if not forest:
        return {}
    branch = sub(powers(forest[:1]), {(0, 0): 1})
    return add(add(branch, shift(marked(forest[0]), 0, 1)), marked(forest[1:]))


def show(forest):
    return "".join("(" + show(tree) + ")" for tree in forest) or "_"


def measure(poly, a, b, size, basis="xy"):
    mass = [0] * (size+1)
    for (i,j), coeff in poly.items():
        first,second = a+j, b
        if basis=="st":
            first,second = a+i,b+j
        mass[i] += coeff * factorial(first) * factorial(second) * factorial(size+a+b+1) // factorial(first+second+1)
    return tuple(mass)


def triple_search(total, additional=0):
    a=2*total+1
    b=3*a
    extra_size=additional+1
    full=total-extra_size+1
    all_forests=forests(full)
    smaller=sum([forests(i) for i in range(full)], ())
    for context in forests(additional):
        common=union(context,((),))
        def signature(forest,point):
            return measure(basic(union(forest,common)),a+point,b+3-point,total+1,"st")
        by_size=defaultdict(list)
        for f in all_forests:
            by_size[len(f)].append((f,signature(f,1)))
        top=defaultdict(list)
        for f in smaller:
            top[len(f)].append((f,signature(f,1)))
        for k in by_size:
            for j in by_size:
                for l in by_size:
                    if j > l:
                        continue
                    for r in top:
                        if signature(by_size[k][0][0],0)[0]!=by_size[j][0][1][0]+by_size[l][0][1][0]+top[r][0][1][0]:
                            continue
                        print("arrangement",total,additional,k,j,l,r)
                        goals={signature(f,0):f for f,_ in by_size[k]}
                        for (_,a1),(_,a2) in product(by_size[j],by_size[l]):
                            for _,a3 in top[r]:
                                check=tuple(i+j+k for i,j,k in zip(a1,a2,a3))
                                if check in goals:
                                    print("hit",goals[check])
                                    return


if __name__=="__main__":
    for total in [3,6,9,12]:
        for additional in range(min(total,4)):
            triple_search(total,additional)
