# [A gap in weakly external colourings](paper.pdf)

**Date:** December 15, 2026

**Status:** Working manuscript. Lean verifies the counterexample in Theorem 1 and the reduction in Lemma 5. The minimum order is a computational finding. The infinite construction and the proof of the sharp degree threshold are informal. Owner review requested.

Colour a graph with two signs. A vertex may have at most one more neighbour of its own sign than of the other. In graphs of maximum degree five, the possible sizes of the positive class have no gaps. [Iarochkin et al., Conjecture 9.5](https://arxiv.org/html/2612.19394v1#S9.Thmtheorem5) asks whether this remains true after limiting the number of positives in a chosen region.

**No.** On the thirteen-vertex graph below, allow at most four positives in vertices 0 through 8. Sizes 4 and 6 work, but every one of the eleven legal colourings of size 5 spends all five positives in the region. The unrestricted theorem and the bisection conclusion remain intact.

- Join each of 0, 1 to each of 4, 5, 9, 10.
- Join each of 2, 3 to each of 6, 7, 8, 11, 12.
- Add the cycle 4–6–5–7–8–4.

The two endpoint sets are `{0,1,2,3}` and `{2,3,4,5,9,10}`. The manuscript also gives connected planar bipartite examples of maximum degree four and an argument that every graph of maximum degree at most three satisfies the quota property.

## Provenance and verification

The lead research agent selected the question, derived a reduction to odd-sized regions, ran the census and formalized the reduction and the refutation. A collaborating AI agent found the graph and developed the subcubic argument. A separate AI audit simplified the latter. The lead independently enumerated the witness, checked the arguments, and developed the two-ring construction. The owner asked for counterexamples, Lean checking and reproducible supporting evidence. No human mathematical validation or priority is claimed.

- [Formal statement map](../../lean/odd-quotas/README.md) · [Lean proof](../../lean/odd-quotas/Quota.lean). Run `lake build` in `lean/odd-quotas/`. Lean 4.36.0 and pinned Mathlib v4.36.0 passed with only the three standard axioms for each reported theorem.
- [Reproduction guide and data provenance](../../experiments/conjecture-lab/bisections/README.md) · [independent Python checker](../../experiments/conjecture-lab/bisections/verify.py).
- [C++ census](../../experiments/conjecture-lab/bisections/census.cpp) · [parallel runner](../../experiments/conjecture-lab/bisections/census_modal.py) · [192 class totals](../../experiments/conjecture-lab/bisections/order12.json).

**Fast check:** From `experiments/conjecture-lab/bisections/`, run `python3 -B verify.py`. All 8,192 colourings are tested; the observed charges are `[-5, -1, 1, 3]`. The checker also enumerates the order-18 two-ring example and validates the class totals (not the individual graphs in the large census).

**Search limits:** Through twelve vertices, the census tested 519,561,323 unlabelled graphs without finding a failure. At order thirteen the graph was found by construction, not a full census. The claim of minimum order depends on the graph generator and checker. A smaller independent witness could overturn minimality without affecting the formal refutation. A proof of the degree threshold must also check the star-cover exchange and quota-cost argument in Theorem 4.

## Build

From [build/](build/), with TeX Live including TikZ:

```sh
latexmk -pdf -silent -interaction=nonstopmode -halt-on-error -outdir=.. paper.tex
latexmk -silent -c -outdir=.. paper.tex
```

## Citation

```bibtex
@misc{conjectureLab2026quota,
  title = {A gap in weakly external colourings: A thirteen-vertex counterexample and the sharp degree threshold},
  author = {{Conjecture Lab}},
  year = {2026},
  note = {AI-generated working manuscript, December 15},
  url = {https://github.com/Addes4/sidep/blob/research/odd-quotas/preprints/A-gap-in-weakly-external-colourings-December-15-2026/paper.pdf}
}
```
