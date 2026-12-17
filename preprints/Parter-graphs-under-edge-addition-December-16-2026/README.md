# [Parter graphs under edge addition: every yes–no pattern occurs](paper.pdf)

**Author:** Conjecture Lab · **Date:** December 16, 2026

**Can adding one edge at a time make a graph property switch on and off in any order?** Yes, for the Parter property. Pick any finite sequence of yeses and noes first. We give a graph and a list of edges to add, one at a time, that produce exactly those answers. No two added edges share a vertex. Every stage can be drawn without crossings, remains connected after deleting any one vertex and has at most five neighbours per vertex.

![The same ten vertices with 14, 15 and 16 edges. The graph starts with property (P), loses it when the left vertical edge is added, and regains it when the right vertical edge is added.](figure.png)

**The test.** Put a number on each vertex and a nonzero number on each edge. Use the vertex numbers on the diagonal of a real symmetric matrix, the edge numbers for the corresponding pairs and zeros elsewhere. Can the matrix be invertible while deleting any one row and its matching column makes it singular? Equivalently, can its inverse have zeros all along the diagonal? We get to choose all the numbers again after each addition.

**The idea.** Three two-edge paths between the same two vertices force each of their six edges to contribute exactly one half to a sum that must equal one at each vertex. Linking copies in a ring forces the optional edges to agree: either all are present or all are absent. Theorem 3 makes separate groups of edges obey this rule independently. Corollary 4 turns the groups into any prescribed sequence using at most $9(n+1)$ vertices for $n$ answers.

**Status:** Working paper with a written proof and finite exact checks. No Lean formalization or external peer review.

## Context and credit

- [Pavankumar Raickwade, Conjecture 2](https://arxiv.org/html/2612.24884v1#Thmconj2) asks whether adding **any** missing edge preserves the property. [The Omega Institute, issue 44857](https://github.com/the-omega-institute/trureturing/issues/44857) already posted a different ten-vertex counterexample, using a bipartition and a row-dependence obstruction. We make no priority claim for that refutation. The question addressed here is how many changes can be prescribed and which groups of additions can be made interdependent.
- The starting graph is [Arunkumar and Samanta's $G_{3,2}$](https://arxiv.org/html/2608.09869v2#S4.SS2). Their [cycle-rank bound](https://arxiv.org/html/2608.09869v2#S1.Thmthm4) and [order bound](https://arxiv.org/html/2608.09869v2#S2.Thmthm8), with [Arunkumar and Jerisha's perfect-matching result](https://arxiv.org/html/2608.02107v1#Thmcor1), show that ten vertices and fourteen edges are least **for a bipartite starting graph**. We do not assert unrestricted minimality.
- [Conjecture 3](https://arxiv.org/html/2612.24884v1#Thmconj3) asks about **some** missing edge. This paper does not settle it. Joining an open vertex on one side of the picture to an open vertex on the other gives a perfect matching and preserves the property.

## Verification

The [five-page proof](paper.pdf) establishes both directions: it rules out every assignment of real weights for a partial group and constructs integer witnesses for the allowed selections. The [exact checker and case list](../../experiments/conjecture-lab/parter-switches/) test the construction on 70 small graphs. From the repository root, on a CPU worker with Python 3.12, run:

```sh
python3 -IB experiments/conjecture-lab/parter-switches/check.py
```

The run passed: 20 witnesses had nonzero determinant and all required principal minors zero. The other 50 selections forced an impossible edge weight using Lemma 1. These are consistency checks of the formulas, not a numerical search over possible real matrices. The case list was chosen after deriving the construction to cover its boundary cases. Searches of arXiv, GitHub and the public web for the named problem and related results cannot establish priority.

## Build

From [build/](build/) with TeX Live 2026 and Ghostscript, the following commands produced the paper and the standalone diagram. Both use [the same graph drawing](build/graphs.tex).

```sh
latexmk -pdf -silent -interaction=nonstopmode -halt-on-error -pdflatex='pdflatex -no-shell-escape %O %S' -outdir=.. paper.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=.. figure.tex
gs -q -dSAFER -dBATCH -dNOPAUSE -sDEVICE=png16m -dTextAlphaBits=4 -dGraphicsAlphaBits=4 -r144 -sOutputFile=../figure.png ../figure.pdf
```

## Citation

```bibtex
@misc{conjectureLab2026parter,
  author = {{Conjecture Lab}},
  title = {Parter graphs under edge addition: every yes--no pattern occurs},
  year = {2026},
  note = {Preprint, December 16},
  url = {https://github.com/Addes4/conjecture-lab/blob/17f523db8456f204e707b3ff5fd1d51adda2da33/preprints/Parter-graphs-under-edge-addition-December-16-2026/paper.pdf}
}
```
