# Graph formalization follow-up

**Requested graph theorems checked; draft awaiting editorial review.** [Assignment on PR 7](https://github.com/Addes4/sidep/pull/7#issuecomment-7765117159) · [published paper](../../preprints/A-gap-in-weakly-external-colourings-December-15-2026/paper.pdf) · [statement map](README.md) · [draft PR 11](https://github.com/Addes4/sidep/pull/11). Base `1390aca67b5083de32664dc5976f8714d3ccc295`; proof changes only on `codex/lean-odd-quotas`.

## Proof obligations

- [x] Published witness, degree bound, endpoint colourings, missing size five and reduction to odd sets. Baseline `lake build Quota` passed in the fresh checkout.
- [x] Lemma 2 for the actual weakly external condition and all admissible blocks; rule out private positives and prove the forbidden size.
- [x] Theorem 3 ingredients: two rings for all even `r ≥ 4`, order, degree set, connectedness, bipartition and planar drawing; block instance, quota and two endpoints.
- [x] Theorem 4: every finite subcubic graph and every eligible quota, including nonemptiness, inward steps, star-cover exchange, claw leaves and complement-cost argument.
- [x] Certify every row of the finite witness table, including the absence of other rows, against the actual thirteen-vertex graph.
- [x] Check the combined theorem statements, including the sharp threshold, in the clean build.
- [x] Minimum order thirteen: all smaller simple graphs of maximum degree at most five including disconnected graphs, and every eligible quota. Coverage and soundness are checked in Lean. The separate Table 2 census totals remain computational observations.
- [x] Independent review of the full hypotheses, clean pinned build, transitive axiom reports, statement map and draft follow-up PR.

## Verification record

The proof authors compiled separate modules. Independent AI source review checked statement correspondence, including the real-plane drawing and the coverage argument, and identified the need to prove exact degree five for the witness. The first monolithic Table 1 check exceeded its resource limit; the proof uses four groups of 2,048 instead.

The complete proof sources of `41660c2` passed a clean `LEAN_NUM_THREADS=1 lake build` on a Modal Linux worker. The build began without project `.olean` files, using only pinned dependency caches. There were no warnings. All 48 axiom reports, including repeated reports from the entry point, contained only `propext`, `Classical.choice` and `Quot.sound`. The [entry point](QuotaProofs.lean) requests the transitive reports for all principal claims.

Compiler: Lean 4.36.0, Linux x86-64, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The worker compared all package revisions to the manifest. For replay on a fresh remote worker use the [build instructions](README.md#reproduction).

The transferred source digest was `730d0acf352f6056cb502a1790cad05ffcf77c2a3033331f06f159466231de9c`. For the 63 Lean files plus `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`, sort the project-relative paths and hash the concatenation of each UTF-8 path, a zero byte and the raw SHA-256 of the file. The digest identifies the input; it is not a proof of coverage.
