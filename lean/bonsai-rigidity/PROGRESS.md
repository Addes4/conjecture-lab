# PR 9 · Lean proof checklist

**Partial.** [Editor assignment](https://github.com/Addes4/sidep/pull/9#issuecomment-7764958976) · [paper](../../preprints/Reconstruction-from-record-cuts-December-16-2026/paper.pdf) · [statement map](README.md). Use `research/bonsai-rigidity`. The target is the paper's stated results against arbitrary competitors where asserted. The unrestricted conjecture is not a target.

## Proof obligations

- [x] Original checkpoint `590b12e`: interpolation and translated numerator implication, sparse integer recovery and near-pair identities **in the integral model**.
- [x] `f3f9ee6`: cite Lillo and Rosas, Remark 7.8, at (2), distinguish the additional recovery claims and rebuild the PDF.
- [x] Finite rooted forests and rooted isomorphism: vertices, ancestor relation, label permutations, cuts, components, expectations and invariance.
- [ ] Provide finite unlabelled types for counting; syntax alone is not a finite space at fixed order.
- [x] Uniform comparison probability as a beta integral, exact piece sum and identification of the actual expectation with the integral model and its coefficients.
- [ ] Identify the size-$k$ boundary sum explicitly with the coefficient of the fringe polynomial in (1).
- [x] Subtree polynomial: recursion, irreducibility, factorization and completeness up to vertex isomorphism, including the change of variables.
- [ ] Section 2: leaf formula (Lillo–Rosas Remark 7.8 for order at least three), initial level, maximum child order and multiplicity, long initial path and singleton formulas.
- [x] Proposition 3.1: nonisomorphic actual trees and exact expected-count difference for all positive indices.
- [x] Section 4: skeleton compression, count of segments, weighted products, interactions, endpoint derivative and first variation.
- [ ] Section 4: first-difference kernels and equal-factor subdivision theorem for **both** inputs.
- [ ] Sections 5–6: derive every gap input, integer coefficient and cluster bound; recover signed levels and endpoint proximity. Prove Theorem 1.4 including the bound independent of order.
- [ ] Sections 7–8: selected groups, no terminal/internal refinements, first branch, consistent nonnegative rounding, vanishing rounded stem and arbitrary-competitor Theorem 1.1.
- [ ] Section 9: orbit variations, zero branch, zero leaf including binary suppression, Theorem 1.2 and the unlabelled exceptional proportion of Corollary 1.3.
- [ ] Section 10: correct comparison using samples and exact breakpoints, inverse candidate coverage and fit validation on the promised input, all and only canonical outputs, and bit complexity on binary compressed and explicit inputs respectively.
- [ ] Independent statement review, clean pinned build, endpoint axiom reports, statement map and PR report. Leave integration and approval to the editor.

## Resume

Use `lean/bonsai-rigidity/` on a fresh **remote** worker with pinned dependencies. Check active jobs first. The finite model, permutation averaging, polynomial factorization and skeleton algebra were separate AI proof efforts. Independent source review identified the distinction between syntax and vertex isomorphism and the need to link the integral to finite permutations. The first builds exposed dependent option/sum equality and decidability issues, corrected in this checkpoint.

The integrated `LEAN_NUM_THREADS=1 lake build` on a clean Modal Linux worker verified all 50 reported declarations without warnings. Only `propext`, `Classical.choice`, `Quot.sound` appeared. The worker checked the manifest, with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Source digest `01764bacf7869e66de633ddc279266ae9a2bd79e9d75e04a59cc94e1af23e44c`: hash the concatenation, in sorted project-relative path order, of the UTF-8 filename, zero byte and raw SHA-256 for each Lean file and the three pin/configuration files.

Next: derive the first differences of the uniform `expectedCount` sequence from the marked recursion, connect each breakpoint and pole to the compressed skeleton and supply the necessary degree bounds. Prove the interpolation step at the actual number of possible poles used by Section 10; the generic `Gap` lemma alone requires a longer sample.
