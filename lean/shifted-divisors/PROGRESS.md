# Divisor-sum formalization follow-up

**Requested number-theory results checked; draft awaiting editorial review.** [Assignment on PR 8](https://github.com/Addes4/sidep/pull/8#issuecomment-7765119533) · [published paper](../../preprints/Divisor-sums-near-the-target-December-15-2026/paper.pdf) · [statement map](README.md) · [draft PR 10](https://github.com/Addes4/sidep/pull/10). Base `1390aca67b5083de32664dc5976f8714d3ccc295`; proof changes only on `codex/lean-shifted-divisors`.

## Proof obligations

- [x] Published prime family, exact gap and semiperfectness, finite obstruction and representation product. Baseline `lake build ShiftedDivisors` passed in the fresh checkout.
- [x] Coprime split formula, simultaneous implications for every shift and explicit conversion to counting inequalities.
- [x] Maximal dense prefix and complementary rough factor; elementary proof of the uniform estimate in Lemma 3.
- [x] Lemma 4: dyadic triples, finite uniform weight bound, control at every prime-power split, removal and uniform bound on the nonseparating set.
- [x] Lemma 5 inputs: seed coverage and propagation, odd abundant dense multiples, quantitative lower estimates for the dense and rough factors, removal by averaging and injectivity of products.
- [x] Assemble both ranges of the uniform covered-product lower estimate in Lemma 5.
- [x] Theorem 2: both bounds uniformly for `1 ≤ H ≤ X` with absolute constants, counting the union over shifts, including odd abundant and relaxed targets.
- [x] Theorem 6 simultaneous upper exception count for `0 ≤ h ≤ H` and density corollary including `h = 0`.
- [x] Theorem 6 matching odd-abundant exception count for `2 ≤ H ≤ X` and sufficiently large `X`.
- [x] Minimum 1,824,795: kernel-checked coverage for every smaller odd abundant integer and checked omission witnesses. Neither external search nor a hash is a proof.
- [x] Independent scope review, clean pinned build, transitive axiom reports, precise statement map and draft follow-up PR.

## Verification record

Checkpoint `59dc9c0` built the individual inputs and reproduced the minimum certificate byte for byte. The final assembly uses `DenseLower.weighted_window` with `goodRoughProducts_card_lower`, and `DenseLower.denseRoughUpTo_card_lower` with complementary factor one in the other range. Independent AI source reviews checked the minimum proof, the counting predicates, the scope of the real parameters, the replacement estimates and the lower-bound assembly.

The full [entry point](DivisorProofs.lean) passed `LEAN_NUM_THREADS=1 lake build` on a clean Modal Linux worker with no project `.olean` files, using only pinned dependency caches. Zero warnings. All 176 axiom reports, including repeated reports from the entry point, used only `propext`, `Classical.choice` and `Quot.sound`. No analytic input is assumed for the two-sided inequalities. This does not certify the empirical search statistics in Section 7.

Compiler: Lean 4.36.0, Linux x86-64, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All package revisions were checked against the manifest. The transferred source digest was `2588e373e6010da65eca06c03a9e75e6c2faba7edd66fd4ee7178467ef6a5da5`. For the 12 Lean files plus `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`, sort the project-relative paths and hash the concatenation of each UTF-8 path, a zero byte and the raw SHA-256 of the file.
