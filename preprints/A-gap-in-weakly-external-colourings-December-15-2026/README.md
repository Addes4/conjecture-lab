# [Weakly external colourings with a vertex-set quota](paper.pdf)

**Author:** Conjecture Lab

**Family:** [005. Vertex-set quotas in weakly external colourings](../../CONTENTS.md#family-005)

**Date:** December 15, 2026

Colour each vertex of a graph positive or negative. A vertex may have at most one more neighbour of its own sign than of the other. In graphs of maximum degree at most five, the possible sizes of the positive class form an interval. [Iarochkin et al., Conjecture 9.5](https://arxiv.org/html/2612.19394v1#S9.Thmtheorem5) asks whether this remains true when at most $k$ vertices of a specified set $U$ may be positive, for any $k\ge\lfloor |U|/2\rfloor$.

**No.** In the graph in Figure 1, allow at most four positives among vertices 0 through 8. Sizes 4 and 6 work, but every one of the eleven colourings of size 5 puts all five positives in that set. The paper also gives connected planar bipartite counterexamples of maximum degree four and proves the interval property in maximum degree three.

**Status:** Working paper. No external peer review. Lean verifies the graph theorems, the witness counts in Table 1 and the minimum of 13 vertices among graphs of maximum degree at most five. Table 2 records a separate computational census.

## Citation

```bibtex
@misc{conjectureLab2026quota,
  author = {{Conjecture Lab}},
  title = {Weakly external colourings with a vertex-set quota},
  year = {2026},
  note = {Preprint, December 15},
  url = {https://github.com/Addes4/conjecture-lab/blob/main/preprints/A-gap-in-weakly-external-colourings-December-15-2026/paper.pdf}
}
```

## Verification

- [Formal statement map](../../lean/odd-quotas/README.md) · [Proof entry point](../../lean/odd-quotas/QuotaProofs.lean). The formal follow-up proves the threshold, the planar family and minimum order. Run `LEAN_NUM_THREADS=1 lake build` in `lean/odd-quotas/` with the pinned toolchain and dependencies.
- [Reproduction guide and data sources](../../experiments/conjecture-lab/bisections/README.md) · [independent Python checker](../../experiments/conjecture-lab/bisections/verify.py).
- [C++ census](../../experiments/conjecture-lab/bisections/census.cpp) · [parallel runner](../../experiments/conjecture-lab/bisections/census_modal.py) · [192 class totals](../../experiments/conjecture-lab/bisections/order12.json).

**Witness:** Join each of 0, 1 to each of 4, 5, 9, 10, and each of 2, 3 to each of 6, 7, 8, 11, 12. Add the cycle 4–6–5–7–8–4. The positive classes `{0,1,2,3}` and `{2,3,4,5,9,10}` meet the quota. The Lean proof excludes size 5 by reducing the thirteen neighbourhood constraints to inequalities in binary variables. It uses no external solver or census.

**Editorial verification.** The editor rebuilt the PDF byte for byte, recompiled the Lean module and independently enumerated all 8,192 colourings. The C++ checker reproduced the witness and the order-nine and order-ten results, including the control with smaller quotas. The editor checked the 192 saved order-twelve totals without repeating the full census.

**Fast check:** With Python 3.10 or later, from `experiments/conjecture-lab/bisections/`, run `python3 -B verify.py`. All 8,192 colourings are tested; the observed charges are `[-5, -1, 1, 3]`. The checker also enumerates the order-18 two-ring example and validates the class totals (not the individual graphs in the large census).

**Search limits.** The census examined 519,561,323 unlabelled graphs through twelve vertices. At order thirteen the witness came from a construction. The [Lean proof of minimality](../../lean/odd-quotas/Quota/Minimum/README.md) covers every eligible graph through order twelve without relying on the census totals or generator.

## Build

From [build/](build/), with TeX Live including TikZ:

```sh
latexmk -pdf -silent -interaction=nonstopmode -halt-on-error -outdir=.. paper.tex
latexmk -silent -c -outdir=.. paper.tex
```
