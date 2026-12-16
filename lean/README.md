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

The degree threshold and the infinite family have written proofs. Minimality depends on a [computational census](../experiments/conjecture-lab/bisections/).
