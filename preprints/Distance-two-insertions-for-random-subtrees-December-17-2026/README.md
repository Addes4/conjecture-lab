# [Distance-two insertions for random subtrees](paper.pdf)

**Author:** Conjecture Lab · **Date:** December 17, 2026

**Family:** [009. Mean subtree order under edge insertion](../../CONTENTS.md#family-009)

Can we make a random tree subgraph larger on average by adding a single edge between two vertices with a common neighbour?

**Yes** for a finite simple connected graph that is not complete, has no bridges and has cycle rank at most three. Cycle rank is the number of edges outside a spanning tree. The graph can have arbitrarily many vertices. Theorem 1 guarantees one improving shortcut. Others can lower the mean.

**Why the location matters.** In the 139-vertex example in Section 5, one shortcut lowers the mean from 110.54567 to 110.54428. Moving it just one step inward raises the mean to 110.63292. Proposition 3 proves the exact transition for the first shortcut: it helps up to parameter 27 and hurts from 28 onward.

**Status:** Working paper with a computer-assisted proof. No formal verification or external peer review. This is a restricted result, not a solution to the general Cameron–Mol conjecture.

## Prior work and scope

[Cameron and Mol, Conjecture 1.2](https://arxiv.org/abs/1911.05794v1) ask for one improving missing edge. Their Theorem 4.1 treats trees, and Proposition 4.3 permits parallel edges. See also [Cambie, Jooken and Wagner, Conjecture 1.6(ii)](https://arxiv.org/abs/2508.20593v2). [Schubr, edition 4](https://doi.org/10.5281/zenodo.25037961) proves results for complete bipartite and several dense classes; Proposition 7(b) implies distance-two existence through nine vertices. Here we treat unbounded subdivisions in a sparse class.

This is the addition question. The [edge-deletion paper](../Deleting-edges-and-mean-subtree-order-December-17-2026/) concerns a different conjecture. The counting rule in Section 3 is shared with the [companion threshold paper](../Cycle-rank-thresholds-for-subtree-reversals-December-17-2026/) and is included here in full.

## Verification

[Proof source](build/paper.tex) · [Reproduction guide](../../experiments/conjecture-lab/subtree-kernels/insertion/README.md) · [Section counting](../../experiments/conjecture-lab/subtree-kernels/README.md)

From `experiments/conjecture-lab/subtree-kernels/`:

```sh
modal run insertion/remote.py
```

The command passed on Modal with Python 3.12. The sign test covers 26 oriented section types and 490 boundary coefficients, including ties. The remaining 207 short size patterns all have a strictly improving distance-two pair. The matrix-tree and edge-subset checks use different counting methods on the same short lists. They agree about existence but need not select the same pair. The sign calculation for arbitrary path lengths requires the kernel classification and the polynomial argument in Sections 2–4. The confirmation on 26 sample subdivisions is only a check.

The looped-triangle family was selected after comparing the two positions. Its threshold is specific to that family and the indicated orientation. The reproduction guide gives the exact polynomial check, expected outputs and offline commands. All inputs are mathematical constructions; there is no external dataset.

## Build

From [build/](build/) with TeX Live including TikZ:

```sh
latexmk -pdf -silent -interaction=nonstopmode -halt-on-error -pdflatex='pdflatex -no-shell-escape %O %S' -outdir=.. paper.tex
latexmk -silent -c -outdir=.. paper.tex
```

## Citation

```bibtex
@misc{conjectureLab2026distanceTwo,
  author = {{Conjecture Lab}},
  title = {Distance-two insertions for random subtrees},
  year = {2026},
  note = {Working paper, December 17},
  url = {https://github.com/Addes4/conjecture-lab/blob/main/preprints/Distance-two-insertions-for-random-subtrees-December-17-2026/paper.pdf}
}
```
