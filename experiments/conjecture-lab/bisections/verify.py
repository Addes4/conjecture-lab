"""Independent vertex-by-vertex checks for the quota counterexamples."""

from collections import Counter
from itertools import pairwise, product
from pathlib import Path
import json
import sys


def circuit(vertices):
    return list(pairwise(vertices + vertices[:1]))


def adjacency(order, edges):
    graph = [set() for _ in range(order)]
    for left, right in edges:
        if left == right or right in graph[left]:
            raise ValueError("Not a simple edge list")
        graph[left].add(right)
        graph[right].add(left)
    return graph


def example():
    edges = list(product([0, 1], [4, 5, 9, 10]))
    edges.extend(product([2, 3], [6, 7, 8, 11, 12]))
    edges.extend(circuit([4, 6, 5, 7, 8]))
    return adjacency(13, edges)


def graph6(graph):
    bits = []
    for vertex, neighbors in enumerate(graph):
        for other in range(vertex):
            bits.append(str(int(other in neighbors)))
    bits.extend(["0"] * (-len(bits) % 6))
    text = "".join(bits)
    digits = [chr(63 + int(text[i:i + 6], 2)) for i in range(0, len(text), 6)]
    return chr(63 + len(graph)) + "".join(digits)


def legal(graph, signs):
    # The paper allows at most one more internal neighbour than external.
    for vertex, neighbors in enumerate(graph):
        difference = signs[vertex] * sum(signs[other] for other in neighbors)
        if difference > 1:
            return False
    return True


def enumerate_spectrum(graph, region, budget):
    full = Counter()
    limited = Counter()
    minimum_spend = {}
    for signs in product((-1, 1), repeat=len(graph)):
        if not legal(graph, signs):
            continue
        size = signs.count(1)
        spend = sum(signs[vertex] == 1 for vertex in region)
        minimum_spend[size] = min(spend, minimum_spend.get(size, spend))
        full[size] += 1
        if spend <= budget:
            limited[size] += 1
    return full, limited, minimum_spend


def check_example():
    graph = example()
    if graph6(graph) != "L?r@xgxoE?E?K?" or max(map(len, graph)) != 5:
        raise AssertionError("Wrong graph")
    region = set(range(9))
    for plus in ({0, 1, 2, 3}, {2, 3, 4, 5, 9, 10}):
        signs = [1 if i in plus else -1 for i in range(13)]
        if not legal(graph, signs) or len(region & plus) > 4:
            raise AssertionError("Illegal witness")
    full, limited, minimum = enumerate_spectrum(graph, region, 4)
    if full != {4: 1, 5: 11, 6: 120, 7: 120, 8: 11, 9: 1}:
        raise AssertionError(full)
    if limited != {4: 1, 6: 57, 7: 63, 8: 11}:
        raise AssertionError(limited)
    print("positive size | legal | within quota | minimum spent")
    for size in sorted(full):
        print(f"{size:13} {full[size]:7} {limited[size]:14} {minimum[size]:15}")
    print("8,192 colourings checked. Charges:", sorted(2 * size - 13 for size in limited))


def prism(blocks):
    edges = []
    for block in range(blocks):
        start = 6 * block
        edges.extend(product(range(start, start + 2), range(start + 2, start + 6)))
    for offset in [2, 3]:
        edges.extend(circuit([6 * block + offset for block in range(blocks)]))
    return adjacency(6 * blocks, edges)


def check_prisms():
    for blocks in (3, 4, 5, 6, 10, 100):
        graph = prism(blocks)
        region = {i for i in range(len(graph)) if i % 6 < 4}
        lower = {i for i in range(len(graph)) if i % 6 < 2}
        upper = lower.symmetric_difference(range(6))
        if set(map(len, graph)) != {2, 4} or len(region) != 4 * blocks:
            raise AssertionError("Incorrect prism degrees or quota")
        for plus in (lower, upper):
            signs = [1 if i in plus else -1 for i in range(len(graph))]
            if not legal(graph, signs) or len(region & plus) != 2 * blocks:
                raise AssertionError("Incorrect endpoint")
        if blocks % 2 == 0:
            sides = [(i // 6 + int(i % 6 < 2)) % 2 for i in range(len(graph))]
            if any(sides[i] == sides[j] for i, row in enumerate(graph) for j in row):
                raise AssertionError("Invalid bipartition")
        if blocks == 3:
            _, limited, _ = enumerate_spectrum(graph, region, 6)
            if 7 in limited or not limited[6] or not limited[8]:
                raise AssertionError(limited)
    print("Prism endpoints checked at 3, 4, 5, 6, 10, 100 blocks; order 18 enumerated.")


def check_report():
    report = json.loads(Path(__file__).with_name("order12.json").read_text())
    shards = report["results"]
    if report["order"] != 12 or report["classes"] != 192:
        raise AssertionError("Unexpected run parameters")
    if sorted(row["residue"] for row in shards) != list(range(192)):
        raise AssertionError("Missing or duplicated shard")
    if any(row["graphs"] <= 0 or row["failures"] or row["examples"] for row in shards):
        raise AssertionError("Empty shard or a counterexample")
    total = sum(row["graphs"] for row in shards)
    if total != 495_369_040 or total != report["graphs"] or report["failures"]:
        raise AssertionError("Incorrect totals")
    print(f"Order 12 report: {len(shards)} shards, {total:,} graphs, zero failures.")


if __name__ == "__main__":
    if "--graph6" in sys.argv:
        print(graph6(example()))
    else:
        check_example()
        check_prisms()
        check_report()
