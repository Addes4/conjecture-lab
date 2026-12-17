# Checking distance-two edge insertions

[Paper and scope](../../../../preprints/Distance-two-insertions-for-random-subtrees-December-17-2026/) · [Counting rules](../README.md)

From `experiments/conjecture-lab/subtree-kernels/`, the quick check is `python3 -B -m insertion.transition`. The full command is `modal run insertion/remote.py`. It runs the following three commands on Python 3.12 CPU workers, at most two at a time. Offline reproduction needs Python 3.10 or newer and the standard library only.

```sh
python3 -B -m insertion.addition
python3 -B -m insertion.audit
python3 -B -m insertion.transition
```

These are exact integer checks. There are no external data files, seeds or numerical tolerances. Allow a minute of CPU time on a typical machine; the check of the transition alone takes less than a second.

## Sign certificate and short cases

`addition.py` uses the kernel and orientation table in Section 2. For each distinct ordered endpoint pair `longest.py` splits a longest section to represent the graph with the proposed shortcut. The variable tail keeps the chosen section's position in the exponent tuples. Use `t = L − a` for its length parameter, where `L` counts internal vertices and `a` is 2 or 3.

For each other variable the replacement `y = Lz/(1+z)` puts the range `0 ≤ y < L` on the nonnegative axis. The test also checks the constant-in-`t` coefficients with each `z` exponent either zero or its maximal degree before substitution. Homogenizing back as in Section 4 covers `y = L`. Merely testing positive values of `z` would miss ties.

Expected totals: `Passed: 26 section types, 490 corners, 207 short cases.` The ten kernel rows of the paper give the term counts. The complete coefficient arrays are regenerated, not looked up. The separate cycle coefficients in ascending powers of `n−4` are `155520, 238464, 141912, 41148, 5832, 324`, including the common scale.

If the maximum is two, an ordinary end move on a tied longest section can qualify when another move does not. Only if **no** longest section qualifies does the graph need the short check. The program enumerates sizes 0, 1 and 2 on all labelled sections, discarding nonsimple graphs, complete graphs and cases covered by the sign test. It tries only nonedges with a common neighbour. For each graph and proposed insertion it sums [Laplacian cofactors](../../subtree-deletion/verify.py) over vertex sets and compares the means by cross multiplication.

## Cross-check

`audit.py` enumerates edge subsets instead. It builds candidates from pairs of neighbours of a middle vertex, searching in reverse order. For one input at each prescribed size threshold it also checks the gain numerator and the three choices in Lemma 2 by directly counting the trees using the two consecutive old edges. Expected output: `Edge subsets passed: 207 short cases and 26 section samples.`

The two methods share `short_graphs`, the graph encoding and the orientation rule. Agreement cannot by itself show that the case split is exhaustive.

## Transition check

`transition.py` constructs the looped triangle before and after the end insertion. The gain numerator has degree at most 21. The checker verifies its stated factorization at 22 distinct integers and checks the two signs on either side of the transition. Section 5 explains why the signs continue over the entire range. It also checks the final example with the inward insertion.

```text
m=27: gain numerator 157151662479630, H(m-3)=18249443680
m=28: gain numerator -701551825253944, H(m-3)=-70528986152
139 vertices (original, end, inward): (363356518, 40167489768) (1392956278, 153983354420) (1366323484, 151160351727)
```
