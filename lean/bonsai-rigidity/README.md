# What Lean checks: record-component counts

The [paper](../../preprints/Reconstruction-from-record-cuts-December-16-2026/paper.pdf) concerns [Lillo and Rosas, Conjecture 6.9](https://arxiv.org/html/2612.18870v1#S6.Thmthm9). The modules verify two algebraic implications in the reconstruction proof and an infinite family of near pairs. They do **not** formalize the entire reconstruction theorem.

## Build

Run `lake build` here with the pinned Lean 4.36.0 and Mathlib v4.36.0. To fetch compiled dependencies on a fresh checkout, run `lake exe cache get` first. [Bonsai.lean](Bonsai.lean) imports the three modules and reports the axioms of fourteen declarations. The build succeeded; each report contained exactly `[propext, Classical.choice, Quot.sound]`.

## Statement map

All names are in `Sidep.Bonsai`.

### [Jump.lean](Bonsai/Jump.lean) — interpolation step of Lemma 5.1

`Gap` specifies a list of distinct pole offsets, one integer polynomial per offset, a bound on their degrees and sufficiently many regular integer samples where the sum of the fractions is zero. The common factorial has already been cleared from the numerators.

- `Gap.pole_zero` clears denominators, interpolates the resulting polynomial and evaluates it at each pole to show that the corresponding numerator vanishes there.
- `large_root` proves that an integer polynomial with every coefficient smaller in magnitude than a root is zero.
- `jump_recovery` combines these statements for two gaps and a translated change of numerator. The rational representation, translation and coefficient bounds for a pair of trees are hypotheses to be established in the written proof.

### [Depth.lean](Bonsai/Depth.lean) — Lemma 6.1

`weighted` is a rational sum with denominators `base + i + 1`. The sequence `edge q width` gives the coefficients of $(1-X)Q(X)$, where $Q$ has coefficients `q` on $0,\ldots,W-1$.

- `small_test` shows that multiplying the summands of a vanishing sum by a bounded test congruent to one common integer modulo their respective denominators preserves vanishing under the given size condition.
- `sparse_depth_recovery` proves that the signed endpoint coefficients all vanish if the original sum is zero, $W>0$, their support and the absolute partial sums are bounded by $m$, and the base exceeds $mW^{m+1}$. It constructs separating products for each endpoint. Deriving the weighted identity from the tree invariant is outside this module.

### [Pairs.lean](Bonsai/Pairs.lean) — integral identity of Proposition 3.1

`Forest` is an expression built from the empty forest, grafting and disjoint union. `cluster` is the rooted subtree polynomial at $(xy,1-y)$; `mark` is the centered marked polynomial divided by $y$, defined without division at zero. `expectation` integrates `mark` over $[0,1]$ and subtracts its value at $x=0$.

- `pair_order`, `step_cluster`, `step_mark` and `reflection` prove the size, two grafting identities and reflection identity for the recursive pair.
- `beta_recurrence` and `beta_formula` evaluate the integrals of $[y(1-y)]^j$ by the fundamental theorem of calculus.
- `centered_difference`, `pair_difference` and `pair_distinct` prove the exact difference $(j!)^2(x^2-2x)/(2(2j+1)!)$ for every natural $j$ and real $x$, and inequality at $x=1$. Both expressions represent trees for $j\ge1$.

The expressions are not quotiented by rooted isomorphism. The interpretation via uniformly random permutations, the passage from polynomial values to coefficient equality, and the isomorphism conclusion are mathematical arguments in the paper. The formalization also leaves the clustering, forest factorization, rounding, reconstruction, counting arguments and Python programs unverified.
