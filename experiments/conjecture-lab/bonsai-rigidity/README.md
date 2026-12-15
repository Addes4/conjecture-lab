# Comparing expected record-component counts

The question is [Lillo and Rosas, Conjecture 6.9](https://arxiv.org/html/2612.18870v1#S6.Thmthm9). The calculations below test the formulas and constructions in the paper. They do not establish the universal or asymptotic results.

Use Python 3.10 or newer with the standard library on one CPU. No input files, network access or random seeds are needed. Run here with assertions enabled:

```sh
python3 -B verify.py
python3 -B variation.py
```

## Compressed trees

`kernels.py` stores a tree as `(length, children)`, with a positive integer length and a tuple of zero or at least two children. The length includes the endpoint. Thus `(3, ())` is a three-vertex rooted path. `subdivide` preserves the root and multiplies all edge lengths by the specified integer. `compare` needs no expansion and works whether or not the paper's sufficient separation condition holds.

```python
from kernels import compare, subdivide

first = (1, ((1, ((2, ()), (3, ()))), (2, ())))
second = (1, ((1, ((1, ()), (3, ()))), (3, ())))
factor = 10**80
print(compare(subdivide(first, factor), subdivide(second, factor)))
```

The result is `(False, 9, factor)` with `factor` printed as an integer. These trees have the same endpoint levels and degrees. Their first unequal **first difference** occurs at index `factor`; a first difference at index `k` is the expected count at `k+1` minus the expected count at `k`. Comparison samples each breakpoint and at most as many points per intervening gap as there are possible poles, using rational arithmetic. A different order is detected without samples. This implements the pairwise comparison, not the enumerator of all realizations.

## Independent checks

`verify.py` generates rooted shapes by unordered multisets of child trees. The small counts agree with [A000081](https://oeis.org/A000081) and the [authors' table](https://github.com/adrianlillo/record_symmetric_function/blob/main/hooks/RESULTS.md). The direct OEIS data-file request returned HTTP 403; the counts were checked against the [public sequence file](https://github.com/oeis/oeisdata/blob/main/seq/A000/A000081.seq). No external tree list is used.

- Expected and observed: 7,813 trees through order 12. The first differences, including two indices after the end, agree with an independent implementation of maximum-label pruning on uncompressed trees. The endpoint derivative agrees with a vertex-by-vertex depth count.
- Direct labelling through order 7: 257,511 permutations. All 1,361 pairs of distinct shapes of the same order in this range were also compared by the compressed test and by pruning. The compressed comparison distinguished every such pair after subdividing both inputs by $2L(L+1)+2$, where $L$ is the larger leaf count in the pair.
- The rational kernel agreed with 96 partial-fraction evaluations. The near pairs at orders 6, 14, 30 and 62 differ at order 2 by `1/12`, `1/60`, `1/280` and `1/1260`, respectively, and agree above order 2.
- The large-subdivision example above uses trees of order $1+8\cdot10^{80}$. It tests an individual comparison, not identification against all possible competitors.

`variation.py` differentiates the segment recursion by the product rule and keeps zero-length segments as independent factors. Through order 12, exact elimination gave independent derivative columns for the 45,733 skeleton-vertex orbits in 7,813 trees. Orbits are computed independently by marking one endpoint and sorting the children recursively. Through order 14 it compared all choices in three local tests:

- 3,652 trees with just one doubled endpoint level: assigning the larger actual height to the other endpoint gave the same variation exactly when an automorphism interchanged the two.
- 1,188 comparisons of inserting one zero-length branch below a fixed parent, with the same number of grouped children; no equal variations.
- 952 comparisons of inserting a zero-length leaf at different interior splits at the same rounded height; no equal variations.

The last two tests start from reduced trees with distinct endpoint heights. The common baseline doubles the rounded heights, then adds one to the chosen endpoint. These tests exercise particular variations, not all possible integer weights. The [Lean guide](../../../lean/bonsai-rigidity/README.md) describes the separate kernel-checked statements.
