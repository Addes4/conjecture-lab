# What Lean checks: the quota counterexample

[Manuscript](../../preprints/A-gap-in-weakly-external-colourings-December-15-2026/paper.pdf) · [Lean module](Quota.lean) · [original Conjecture 9.5](https://arxiv.org/html/2612.19394v1#S9.Thmtheorem5)

From this directory run `lake build` with Lean 4.36.0 and pinned Mathlib v4.36.0. The sole direct import is `Mathlib.Combinatorics.SimpleGraph.Finite`. `lake exe cache get Mathlib.Combinatorics.SimpleGraph.Finite` can fetch its compiled dependencies on a new checkout.

The namespace is `Sidep.Quota`. The positive class is a `Finset` of vertices. A vertex of degree $d$ may have at most $(d+1)/2$ neighbours of its own sign, using natural-number division. `attainable` records the number of positive vertices, not the charge: size $s$ is charge $2s-n$. `interval` requires nonemptiness and all intermediate sizes.

| Declaration | Claim |
|---|---|
| `odd_region_reduction` | For any complement-closed family on a finite set, all eligible quotas reduce to the unrestricted case and odd regions with minimum eligible budget. |
| `graph_reduction` | This equivalence holds for the weakly external colourings of any finite simple graph. |
| `Witness.graph`, `Witness.region` | The thirteen symmetric loop-free rows and the nine marked vertices in Theorem 1. |
| `Witness.four`, `Witness.six` | The specified sets of size 4 and 6 satisfy every vertex constraint and spend at most 4 in the region. |
| `Witness.not_five` | No set of size 5 meets both conditions. The proof derives integer inequalities for the actual neighbour sets. A closed arithmetic lemma uses `decide +kernel` over thirteen binary indicators. |
| `Witness.counterexample` | The graph has maximum degree at most 5, the region has size 9, the budget 4 is eligible and the restricted spectrum is not an interval. |
| `Witness.refute_universal` | The universal assertion already fails on the vertex type `Fin 13`. |

The successful build printed `[propext, Classical.choice, Quot.sound]` for `graph_reduction` and for all five witness theorems printed by the module. No `native_decide`, extra axioms, or unfinished proofs are used.

**Outside the formalization:** the infinite constructions, positive subcubic result, exact counts of colourings, graph enumeration, and minimality. In particular, the formal refutation does not require the search program, external graph data, or the authors' unrestricted interval theorem.
