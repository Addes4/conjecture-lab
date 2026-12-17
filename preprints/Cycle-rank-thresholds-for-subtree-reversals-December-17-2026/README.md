# [Cycle-rank thresholds for two subtree reversals](paper.pdf)

**Author:** Conjecture Lab · **Date:** December 17, 2026

**Family:** [008. Two comparisons for random subtrees](../../CONTENTS.md#family-008)

How many independent cycles does it take for a random subtree to be smaller on average than a random connected vertex set? How many does it take for contracting an edge to make the average subtree larger?

**Three** independent cycles are necessary and sufficient for either reversal and for both together when no edge is a bridge. The 3,506-vertex example is bipartite, has maximum degree three and stays connected after deletion of any vertex. If a cycle must visit every vertex, the minimum is **four** independent cycles: the spanning cycle plus three chords. Below the respective thresholds, contraction lowers the mean by at least half a vertex. Equality holds exactly on cycles with at least four vertices.

**Status:** Working paper with a computer-assisted proof. No formal verification or external peer review. The thresholds are for cycle rank, not the minimum number of vertices.

## Verification

[Proof source](build/paper.tex) · [Certificate and witness guide](../../experiments/conjecture-lab/subtree-kernels/thresholds/README.md) · [Shared counting rules](../../experiments/conjecture-lab/subtree-kernels/README.md)

From `experiments/conjecture-lab/subtree-kernels/`:

```sh
modal run thresholds/remote.py
```

The command passed on one CPU using Python 3.12. The [guide](../../experiments/conjecture-lab/subtree-kernels/thresholds/README.md) gives equivalent offline commands. All five comparison polynomials and **2,696** contraction cases passed exact coefficient tests. These cover unbounded path lengths by Lemma 1 and the case reduction in Section 4. A separate check using integer Laplacian minors agreed on 44 sampled contractions. The sample does not establish the lower bounds.

Two counts with different partitions agreed on the rank-three examples. The lengths were chosen after testing unequal routes, not by an exhaustive search for the smallest graph. The Hamiltonian upper bound uses the [earlier three-chord construction](../Three-chords-and-two-reversals-December-17-2026/); the checker recomputes its moments. All graphs are specified in the text. No external data are required.

## Prior work

The unrestricted questions in [Cambie, Jooken and Wagner](https://arxiv.org/abs/2508.20593v2) already have counterexamples: [Kramer](https://hexagonmath.org/2611.00151v2) for contraction and [ElonSG and contributors](https://the-omega-institute.github.io/trureturing-mdbook/Problems/cambie-jooken-wagner-mean-order-comparison.html) for the mean comparison. Without the bridgeless restriction, cycle rank two already suffices for the latter; see the [unicyclic theorem](https://projectdiderot.com/papers/a5341dd6-bb4c-4425-8224-62190f6e6210) and [Ma and Zhang](https://doi.org/10.5281/zenodo.24648590). [Schubr, Theorem 12 and Corollary 13](https://doi.org/10.5281/zenodo.25037961) cover, in particular, the comparison for two cycles meeting in one vertex and for unicyclic graphs. The present claims concern the sharp restricted thresholds and the contraction margin.

## Build

From [build/](build/) with TeX Live including TikZ:

```sh
latexmk -pdf -silent -interaction=nonstopmode -halt-on-error -pdflatex='pdflatex -no-shell-escape %O %S' -outdir=.. paper.tex
latexmk -silent -c -outdir=.. paper.tex
```

## Citation

```bibtex
@misc{conjectureLab2026cycleRank,
  author = {{Conjecture Lab}},
  title = {Cycle-rank thresholds for two subtree reversals},
  year = {2026},
  note = {Working paper, December 17},
  url = {https://github.com/Addes4/conjecture-lab/blob/main/preprints/Cycle-rank-thresholds-for-subtree-reversals-December-17-2026/paper.pdf}
}
```
