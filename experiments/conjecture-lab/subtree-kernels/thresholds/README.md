# Checking the cycle-rank thresholds

[Paper and scope](../../../../preprints/Cycle-rank-thresholds-for-subtree-reversals-December-17-2026/) · [Counting rules](../README.md)

From `experiments/conjecture-lab/subtree-kernels/` use `modal run thresholds/remote.py` for the full check on a single CPU. The three equivalent offline commands use Python 3.10 or later and only the standard library:

```sh
python3 -B -m thresholds.witness
python3 -B -m thresholds.certify
python3 -B -m thresholds.audit
```

The full check took about four worker-seconds on Modal with Python 3.12, excluding startup. There are no downloaded inputs, seeds or numerical tolerances.

## Witnesses

`witness.py` first compares two counting methods with different partitions. The first enumerates selected terminals and joined sections on the four-terminal kernel. The second conditions only on the two hubs C and D. Both rely on the path-gap identity in the paper. Each ordered pair below is `(count, sum of orders)`.

| Order | Connected sets | Trees |
|---:|---:|---:|
| 1,405 | (76345939124, 78121904583363) | (150014489359, 153492959867315) |
| 3,506 | (5785296700290, 14752495749687126) | (10047585056849, 25619759064882928) |
| 3,505 after contraction | (2964705797774, 7572521609645813) | (5803159085809, 14805262138742965) |

The checker also recomputes the [5,102-vertex example](../../three-chords/) using the six chord ends as terminals. It cross-multiplies the counts and prints five strictly positive gaps: two comparison gaps for the new examples, one contraction gap for the larger one, and both gaps on the earlier Hamiltonian example.

## Lower bounds

`boundary.py` lists all five models. An integer fixes a section size; a one-tuple `(a,)` denotes `a+x` with `x` a fresh nonnegative variable. A direct edge contraction merges its two terminals. A contraction in a longer section removes one interior vertex. The result keeps all distinct paths but simplifies duplicate graph edges. In particular a triangular loop becomes a pendant edge.

`certify.py` checks the following output, including a positive constant for every polynomial. The last column counts a section choice and a length box, not a single graph.

```text
two-loops: 29 comparison terms, 8 contraction cases
theta: 111 comparison terms, 108 contraction cases
shared: 149 comparison terms, 180 contraction cases
disjoint: 481 comparison terms, 864 contraction cases
crossing: 637 comparison terms, 1536 contraction cases
All 2696 contraction cases have a strictly positive half-drop margin.
```

`audit.py` uses the [matrix-tree implementation](../../subtree-deletion/verify.py) on small expanded graphs, identifying actual endpoints and discarding duplicate edges. It reports `Direct checks of contractions: 44`. It shares the model list with the sign calculation. Neither this sample nor the witness checks certify the classification of graph shapes; that argument is in the paper.
