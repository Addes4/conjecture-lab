# Computational checks

Each study includes a small example that can be checked locally. The [Lean statement maps](../lean/) explain which claims have formal proofs.

| Research question | Evidence and limits | Reproduce |
| --- | --- | --- |
| [Can a quota create a gap in colouring sizes?](../CONTENTS.md#family-005) | Exhaustive enumeration of the 13-vertex witness. The large census is a separate computation. | [Protocol](conjecture-lab/bisections/) · [Witness check](conjecture-lab/bisections/verify.py) |
| [Can distinct divisors represent the preceding integer?](../CONTENTS.md#family-006) | Two integer searches for the first odd abundant exception and tests of the counting formula. | [Protocol](../preprints/Divisor-sums-near-the-target-December-15-2026/#verification) · [Witness check](conjecture-lab/shifted-divisors/verify.py) |
| [Can deleting almost any edge raise the average subtree size?](../CONTENTS.md#family-007) | Counts for a 20-vertex graph and rational bounds for a larger construction. | [Protocol](conjecture-lab/subtree-deletion/) · [Checker](conjecture-lab/subtree-deletion/verify.py) |
| [Can both subtree comparisons fail on one graph?](../CONTENTS.md#family-008) | Counts by chord endpoints and inner-cycle intervals, plus exhaustive small examples. | [Protocol](conjecture-lab/three-chords/) · [Checker](conjecture-lab/three-chords/verify.py) |
| [How many shortcuts does a ring need?](../CONTENTS.md#family-008) | Exact witnesses, polynomial signs for five graph shapes and 44 sampled contractions. | [Protocol](conjecture-lab/subtree-kernels/thresholds/) · [Certificates](conjecture-lab/subtree-kernels/thresholds/certify.py) |
| [Can a two-step shortcut raise the average subtree size?](../CONTENTS.md#family-009) | Polynomial signs for long paths and two exact counts on the same 207 short patterns. | [Protocol](conjecture-lab/subtree-kernels/insertion/) · [Transition example](conjecture-lab/subtree-kernels/insertion/transition.py) |

## Quick checks

From the repository root, use Python 3.11 or later. These checks run offline with the standard library.

```sh
python3 experiments/conjecture-lab/bisections/verify.py
python3 experiments/conjecture-lab/shifted-divisors/verify.py --minimum
python3 experiments/conjecture-lab/shifted-divisors/separation.py
python3 experiments/conjecture-lab/subtree-deletion/verify.py
python3 experiments/conjecture-lab/three-chords/verify.py
python3 experiments/conjecture-lab/three-chords/check_arcs.py
python3 experiments/conjecture-lab/three-chords/check_small.py
```

The colouring check enumerates all 8,192 colourings of the witness and validates the saved census totals. It does not repeat the large census. The divisor searches agree on 3,629 smaller odd abundant integers before the first exception. The separation check tests the counting identity on finite examples. The [formal proofs](../lean/) cover the colouring and divisor results.

The deletion checker reproduces the example counts and tests the bounds at parameter 64. The three-chord checks compare two ways of counting the same objects and enumerate vertex and edge subsets on tiny graphs. The general arguments in both papers are written proofs.

## Computer-assisted proofs

From `experiments/conjecture-lab/subtree-kernels/`:

- `modal run thresholds/remote.py` replays the threshold examples, sign certificates and contraction audit.
- `modal run insertion/remote.py` checks the two shortcut positions, the longest-section rule including ties, and both counts for short paths.

The [shared counting rules](conjecture-lab/subtree-kernels/) and each study guide explain the inputs, offline equivalents and limits. The classification of graph shapes is a written argument.
