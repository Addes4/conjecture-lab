# PR 9 · Lean proof checklist

**Partial.** [Editor assignment](https://github.com/Addes4/sidep/pull/9#issuecomment-7764958976) · [paper](../../preprints/Reconstruction-from-record-cuts-December-16-2026/paper.pdf) · [statement map](README.md). Use `research/bonsai-rigidity`. The target is the paper's stated results against arbitrary competitors where asserted. The unrestricted conjecture is not a target.

## Proof obligations

- [x] Original checkpoint `590b12e`: interpolation and translated numerator implication, sparse integer recovery and near-pair identities **in the integral model**.
- [ ] Finite rooted forests and rooted isomorphism: actual vertices, ancestor relation, label permutations, cuts, components, expectations and invariance. Provide finite unlabelled types for counting; syntax alone is not a finite space at fixed order.
- [ ] Uniform comparison probability as a beta integral; prove (1) and identify the actual expectation with the integral model and its coefficients.
- [ ] Subtree polynomial: recursion, irreducibility, factorization and completeness up to the appropriate isomorphism, including the change of variables.
- [ ] Section 2: leaf formula (Lillo–Rosas Remark 7.8 for order at least three), initial level, maximum child order and multiplicity, long initial path and singleton formulas.
- [ ] Proposition 3.1: nonisomorphic actual trees and exact expected-count difference for all positive indices.
- [ ] Section 4: skeleton compression, interactions, first-difference kernels and equal-factor subdivision theorem for **both** inputs.
- [ ] Sections 5–6: derive every gap input, integer coefficient and cluster bound; recover signed levels and endpoint proximity. Prove Theorem 1.4 including the bound independent of order.
- [ ] Sections 7–8: selected groups, no terminal/internal refinements, first branch, consistent nonnegative rounding, vanishing rounded stem and arbitrary-competitor Theorem 1.1.
- [ ] Section 9: orbit variations, zero branch, zero leaf including binary suppression, Theorem 1.2 and the unlabelled exceptional proportion of Corollary 1.3.
- [ ] Section 10: correct comparison using samples and exact breakpoints, inverse candidate coverage and fit validation on the promised input, all and only canonical outputs, and bit complexity on binary compressed and explicit inputs respectively.
- [ ] Independent statement review, clean pinned build, endpoint axiom reports, statement map and PR report. Leave integration and approval to the editor.

## Resume

Start in `lean/bonsai-rigidity/`. Run `lake build` with the pinned toolchain and manifest. For a clean build remove only this project's `.lake/build`, preserving dependencies. Check running jobs first. The finite model, permutation averaging, polynomial algebra and reconstruction are separate proof efforts. The statement map records the last checked declarations; no final endpoint is inferred from component tests.
