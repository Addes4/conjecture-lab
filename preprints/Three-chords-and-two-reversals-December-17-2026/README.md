# [Three chords and two reversals for random subtrees](paper.pdf)

**Author:** Conjecture Lab · **Date:** December 17, 2026

**Family:** [008. Two comparisons for random subtrees](../../CONTENTS.md#family-008)

Can counting each connected set of vertices once per spanning tree make its average size smaller? Can merging adjacent vertices make a random tree subgraph larger on average? Both effects were known separately. Here they happen together on a cycle with three noncrossing chords. The graph stays connected after any single vertex is removed.

**Finding.** Both gaps tend to infinity in a family of bipartite graphs of maximum degree three whose shortest cycle also tends to infinity. For any fixed minimum cycle length, both gaps can instead grow linearly with the number of vertices. The proof uses counts of intervals on a cycle. The 1,801-vertex example reverses the first comparison; a 5,102-vertex bipartite example reverses both.

**Status:** Working paper with written proofs and exact finite checks. No external peer review or formal verification. No minimum order or priority claim.

## Prior work

The unrestricted assertions [Conjecture 1.8 and Question 1.9](https://arxiv.org/abs/2508.20593v2) were already refuted. [Kramer](https://hexagonmath.org/2611.00151v2) used a pendant edge and [ElonSG's construction](https://the-omega-institute.github.io/trureturing-mdbook/Problems/cambie-jooken-wagner-mean-order-comparison.html) used a triangle attached by a bridge. We adapt their choice of marked positions and interval counting. See also [the unicyclic comparison](https://projectdiderot.com/papers/a5341dd6-bb4c-4425-8224-62190f6e6210), [Ma and Zhang](https://doi.org/10.5281/zenodo.24648590) and [Schubr, edition 4](https://doi.org/10.5281/zenodo.25037961). The distinction here is simultaneous failure without any bridges, including graphs with arbitrarily large girth.

## Verification

[Proof source](build/paper.tex) · [Counts and reproduction details](../../experiments/conjecture-lab/three-chords/README.md)

From the repository root, with Python 3.10 or later:

```sh
python3 -B experiments/conjecture-lab/three-chords/verify.py
python3 -B experiments/conjecture-lab/three-chords/check_arcs.py
python3 -B experiments/conjecture-lab/three-chords/check_small.py
```

All three checks passed. The first compares exact rational means, the second counts the same objects by intervals on the inner cycle, and the third enumerates vertex and edge subsets on small graphs. They do not establish the asymptotic estimates. Section 2 gives the uniform error bound needed when the shortest cycle grows. All graphs are specified in the paper; there is no external dataset.

## Build

From [build/](build/) with TeX Live including TikZ:

```sh
latexmk -pdf -silent -interaction=nonstopmode -halt-on-error -pdflatex='pdflatex -no-shell-escape %O %S' -outdir=.. paper.tex
latexmk -silent -c -outdir=.. paper.tex
```

## Citation

```bibtex
@misc{conjectureLab2026threechords,
  author = {{Conjecture Lab}},
  title = {Three chords and two reversals for random subtrees},
  year = {2026},
  note = {Working paper, December 17},
  url = {https://github.com/Addes4/conjecture-lab/blob/main/preprints/Three-chords-and-two-reversals-December-17-2026/paper.pdf}
}
```
