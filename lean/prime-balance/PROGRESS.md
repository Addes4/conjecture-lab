# PR 6 · Lean proof checklist

**Partial.** [Editor assignment](https://github.com/Addes4/sidep/pull/6#issuecomment-7764956610) · [paper](../../preprints/Counting-prime-balance-December-15-2026/paper.pdf) · [statement map](README.md). Work only on `research/prime-balance`. The target is the published wording of Theorems 1–3 for every fixed prime, with the real cutoff tending to infinity. A conditional implication is not a completed milestone.

## Proof obligations

- [x] Original checkpoint `291e745`: exponent criterion, exact split, finite error for base two at natural cutoffs and a **conditional** transfer.
- [ ] Arbitrary prime: exact support, signed exponent, both branches of (4), finiteness and (5) at natural cutoffs.
- [ ] Real cutoffs: cost as a prime sum, comparison with the formal lift for negative exponents, exact relaxed and exceptional counts. Do not round the relaxed cutoff: the formal size of 81 at base two is 40.5.
- [ ] Euler calculus: convergence, local prime laws, derivatives, existence and uniqueness of the saddle, moment bounds.
- [ ] Establish the weighted law on actual integers and independence, with all normalization and tail estimates (or an exact finite-product reduction with controlled truncation).
- [ ] Prime distribution: ordinary and quantitative PNT, uniform weighted prime sums, active-prime and size equivalents (7), (9), (10); prove or import the quantitative remainder with audited dependencies.
- [ ] Local limit: characteristic functions on the central window, intermediate decay and outer tail, Gaussian integral and both boundary tests. Include marked events with possibly vanishing probability.
- [ ] Theorem 1: remove the weighting, control the bad exponents, discharge transfer and prove the relative equivalent. Derive (13), minimize with the remainder controlled and prove (2) with its exact constant.
- [ ] Theorem 2: next-prime decomposition, absent-prime terms, floor errors, restoration of positivity, and (3) for the **exact** relaxed count.
- [ ] Theorem 3: concentration and joint convergence under the uniform solution sample including 1, slack, every fixed finite prime set (also empty), and centered largest prime with the stated Gumbel law.
- [ ] Independent statement review, clean pinned build, all endpoint axiom reports, final statement map and PR report. Leave integration and approval to the editor.

## Resume

Start in `lean/prime-balance/` with the pinned toolchain and manifest. Use `lake build`; for a clean project build remove only the local `.lake/build` outputs, preserving dependency checkouts. Check running builds before starting another. The arithmetic and Euler proofs have separate owners; integration, actual counts and the final hypotheses are a separate review step. See the statement map for the last checked declarations.
