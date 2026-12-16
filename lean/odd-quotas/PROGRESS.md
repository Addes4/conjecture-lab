# Graph formalization follow-up

**Partial.** [Assignment on PR 7](https://github.com/Addes4/sidep/pull/7#issuecomment-7765117159) · [published paper](../../preprints/A-gap-in-weakly-external-colourings-December-15-2026/paper.pdf) · [statement map](README.md). Base `1390aca67b5083de32664dc5976f8714d3ccc295`; proof changes only on `codex/lean-odd-quotas`. The published paper, old PR and shared catalogue are outside this follow-up.

## Proof obligations

- [x] Published witness, degree bound, endpoint colourings, missing size five and reduction to odd sets. Baseline `lake build Quota` passed in the fresh checkout.
- [x] Lemma 2 for the actual weakly external condition and all admissible blocks; rule out private positives and prove the forbidden size.
- [x] Theorem 3 ingredients: two rings for all even `r ≥ 4`, order, degree set, connectedness, bipartition and planar drawing; block instance, quota and two endpoints.
- [x] Theorem 4: every finite subcubic graph and every eligible quota, including nonemptiness, inward steps, star-cover exchange, claw leaves and complement-cost argument.
- [x] Certify every row of the finite witness table, including the absence of other rows, against the actual thirteen-vertex graph.
- [ ] Check the combined theorem statements, including the sharp threshold, in the clean build.
- [ ] Prove minimum order thirteen: cover all smaller simple graphs of maximum degree at most five including disconnected graphs, and every eligible quota. Prove any generator reduction, exhaustiveness and soundness in Lean. External counts are not a certificate.
- [ ] Independent review of the full hypotheses, clean pinned build, transitive axiom reports, statement map and draft follow-up PR.

## Resume

Use a fresh **remote** build in `lean/odd-quotas/`. Check for active jobs before launching another. The proof authors compiled separate modules and independent readers checked the statement correspondence, including the real-plane drawing and the coverage argument. The first monolithic Table 1 check exceeded its resource limit; the proof uses four groups of 2,048 instead. The assembled minimum certificate must pass a fresh build of all sources, not just replay from pre-existing objects. No inference about coverage is made from the published census.
