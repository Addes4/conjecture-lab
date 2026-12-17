# Formal verification

Each directory is a separate Lean project. Its statement map links the paper to the declarations and lists the assumptions and results outside the formal proof. The [manuscript map](../CONTENTS.md) gives the research context.

## Checking a proof

Use Lean 4.36.0 and the pinned Mathlib v4.36.0. In the directory for one study, run the following commands. The first fetches compiled dependencies and can be skipped if they are already available.

```sh
lake exe cache get
lake build
```

The modules include `#print axioms` commands. Each reported declaration below used only `[propext, Classical.choice, Quot.sound]`. Read the hypotheses in the linked module when interpreting the result.

## [005. Vertex-set quotas in weakly external colourings](../CONTENTS.md#family-005)

[Paper](../preprints/A-gap-in-weakly-external-colourings-December-15-2026/paper.pdf) · [Statement map](odd-quotas/) · [Quota.lean](odd-quotas/Quota.lean)

In `Sidep.Quota.Witness`, `four` and `six` give legal colourings and `not_five` excludes the intermediate size. The declarations `counterexample` and `refute_universal` establish the failure of the quota conjecture. Separately, `Sidep.Quota.graph_reduction` reduces the tests to the unrestricted case and minimum quotas on odd sets.

The [entry point](odd-quotas/QuotaProofs.lean) checks the witness counts, planar family, subcubic theorem and sharp degree threshold. `Minimum.through_twelve` covers all graphs with at most twelve vertices and maximum degree at most five. The proof of minimum order is independent of the [computational census](../experiments/conjecture-lab/bisections/).

## [006. Sums of distinct divisors near their target](../CONTENTS.md#family-006)

[Paper](../preprints/Divisor-sums-near-the-target-December-15-2026/paper.pdf) · [Statement map](shifted-divisors/) · [ShiftedDivisors.lean](shifted-divisors/ShiftedDivisors.lean)

In `Sidep.ShiftedDivisors`, `family` and `sharp_gap` establish the obstruction and exact deficit for $945p$ with prime $p>1921$. The declaration `semiperfect_multiple` covers all positive multiples of 945. Under the separation inequality in the statement map, `representation_product` counts representations by splitting a choice of divisors into two independent choices.

`least_counterexample` proves minimality independently of the [two searches](../experiments/conjecture-lab/shifted-divisors/verify.py). The [entry point](shifted-divisors/DivisorProofs.lean) also checks the uniform bounds, one exceptional set for all shifts in the window, and the fixed-shift density conclusion. The numerical table is separate.
