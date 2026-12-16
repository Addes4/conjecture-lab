# Divisor-sum formalization follow-up

**Partial.** [Assignment on PR 8](https://github.com/Addes4/sidep/pull/8#issuecomment-7765119533) · [published paper](../../preprints/Divisor-sums-near-the-target-December-15-2026/paper.pdf) · [statement map](README.md). Base `1390aca67b5083de32664dc5976f8714d3ccc295`; proof changes only on `codex/lean-shifted-divisors`. The paper and shared catalogue are outside this follow-up.

## Proof obligations

- [x] Published prime family, exact gap and semiperfectness, finite obstruction and representation product. Baseline `lake build ShiftedDivisors` passed in the fresh checkout.
- [x] Coprime split formula, simultaneous implications for every shift and explicit conversion to counting inequalities.
- [x] Maximal dense prefix and complementary rough factor; elementary proof of the uniform estimate in Lemma 3.
- [x] Lemma 4: dyadic triples, finite uniform weight bound, control at every prime-power split, removal and uniform bound on the nonseparating set.
- [x] Lemma 5 inputs: seed coverage and propagation, odd abundant dense multiples, quantitative lower estimates for the dense and rough factors, removal by averaging and injectivity of products.
- [ ] Assemble both ranges of the uniform covered-product lower estimate in Lemma 5.
- [ ] Theorem 2: both bounds uniformly for `1 ≤ H ≤ X` with absolute constants, counting the union over shifts, including odd abundant and relaxed targets.
- [x] Theorem 6 simultaneous upper exception count for `0 ≤ h ≤ H` and density corollary including `h = 0`.
- [ ] Theorem 6 matching odd-abundant exception count for `2 ≤ H ≤ X`.
- [x] Minimum 1,824,795: kernel-checked coverage for every smaller odd abundant integer and checked omission witnesses. Neither external search nor a hash is a proof.
- [ ] Independent scope review, clean pinned build, transitive axiom reports, precise statement map and draft follow-up PR.

## Resume

The first checkpoint built `ShiftedDivisors.Minimum`, `Split`, `Dense`, `Mertens`, `Coverage`, `Upper`, `DenseLower` and `RoughLower` as individual Lake targets, and reproduced the minimum certificate byte for byte. Independent source review traced the pruning and coverage logic. Run final integration in a clean **remote** worker with the pinned manifest, checking for running jobs before starting another. Assemble `DenseLower.weighted_window` with `goodRoughProducts_card_lower`, and use `DenseLower.denseRoughUpTo_card_lower` with complementary factor one in the other range.
