# PR 6 · Lean proof checklist

**Partial.** [Editor assignment](https://github.com/Addes4/sidep/pull/6#issuecomment-7764956610) · [paper](../../preprints/Counting-prime-balance-December-15-2026/paper.pdf) · [statement map](README.md). Work only on `research/prime-balance`. The target is the published wording of Theorems 1–3 for every fixed prime, with the real cutoff tending to infinity. A conditional implication is not a completed milestone.

## Proof obligations

- [x] Original checkpoint `291e745`: exponent criterion, exact split, finite error for base two at natural cutoffs and a **conditional** transfer.
- [x] `451c715`: credit Dutta's fixed-support cost calculation and Mapika's leading term, rebuild the paper.
- [x] Arbitrary prime: exact support, signed exponent, both branches of (4), finiteness and (5) at natural cutoffs.
- [x] Real cutoffs: cost as a prime sum, signed-power tests and finite bounds for $X\ge1$. Do not round the relaxed cutoff: the formal size of 81 at base two is 40.5.
- [x] Euler calculus: convergence, local prime laws, derivatives, existence and uniqueness of the saddle, moment bounds.
- [x] Weighted law on actual integers: normalization and the Euler-product identity with prime gates, including the Fourier pairing.
- [x] Ordinary PNT, active-prime and size equivalents (7), (10), finite Abel error estimates.
- [ ] Quantitative prime error for the logarithmic expansion and extreme-prime tail; prove or import the stronger input and check its transitive assumptions. Establish (9) and the required concentration estimates.
- [x] Schwartz local limit: central window, intermediate decay and outer tail, Gaussian normalization, marked-event additive errors.
- [ ] Both boundary tests, including the cutoff atom and marked events of possibly vanishing probability.
- [ ] Theorem 1: remove the weighting, control the bad exponents, discharge transfer and prove the relative equivalent. Derive (13), minimize with the remainder controlled and prove (2) with its exact constant.
- [ ] Theorem 2: next-prime decomposition, absent-prime terms, floor errors, restoration of positivity, and (3) for the **exact** relaxed count.
- [ ] Theorem 3: concentration and joint convergence under the uniform solution sample including 1, slack, every fixed finite prime set (also empty), and centered largest prime with the stated Gumbel law.
- [ ] Independent statement review, clean pinned build, all endpoint axiom reports, final statement map and PR report. Leave integration and approval to the editor.

## Resume

Build only on a **remote worker**, from `lean/prime-balance/`, with the pinned toolchain and manifest. Check running builds before starting another. Use separate project build directories and a shared pinned dependency cache.

The first integrated Linux checkpoint passed `LEAN_NUM_THREADS=1 lake build` from a clean project on Modal. The worker verified every dependency revision and used Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Zero warnings; all 85 transitive axiom reports (including repeats) used only `propext`, `Classical.choice` and `Quot.sound`. Source digest `13a3575a4278294e1a8f4e084d78956329a084b4857aea94c133f29f1b558f72`: hash the concatenation, in sorted project-relative path order, of the UTF-8 filename, zero byte and raw SHA-256 for each Lean file and the three pin/configuration files.

Separate AI proof efforts developed the arithmetic, series, prime-sum, Fourier and integer-law modules. Independent review highlighted that the relaxed real cutoff is not an integer and that a Fourier product must be related to the integer sample before unweighting. The first clean runs exposed cast, summation-scope and support simplification failures; those were corrected. Next: combine the integer pairing with marked and unmarked Schwartz estimates, prove the boundary sandwich and transfer the unweighted count. Do not use an approximation in place of the exact relaxed count in Theorem 2.
