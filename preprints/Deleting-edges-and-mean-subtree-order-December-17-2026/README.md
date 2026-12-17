# [Deleting edges and mean subtree order](paper.pdf)

**Author:** Conjecture Lab · **Date:** December 17, 2026

**Family:** [007. Mean subtree order under edge deletion](../../CONTENTS.md#family-007)

Can deleting an edge keep a graph connected and lower the average size of its tree subgraphs? [Cambie, Jooken and Wagner, Conjecture 1.6(i)](https://arxiv.org/html/2508.20593v2) asks for one such edge in every connected graph containing a cycle.

**Findings.** In a cactus (no edge belongs to two cycles), two such edges always exist on the same cycle, and two is the best guarantee. One exists when the cyclic blocks can also be cliques or complete bipartite graphs. Conversely, the fraction of edges giving the opposite sign can approach one even as vertex connectivity grows. In a small illustration, deleting any of 28 of the 52 edges raises the mean.

**Status:** Working paper with written proofs and exact finite checks. No formal verification or external peer review. The general conjecture for arbitrary cyclic blocks with bridges is unresolved here.

## Verification

- [Proof source](build/paper.tex) · [Finite checks](../../experiments/conjecture-lab/subtree-deletion/README.md) · [Checker](../../experiments/conjecture-lab/subtree-deletion/verify.py)
- The paper counts singletons and distinguishes different trees on the same vertex set. The central-block step uses [Proposition 2.1 of the source paper](https://arxiv.org/abs/2508.20593v2). The closest earlier existence result is [the unicyclic case](https://projectdiderot.com/papers/dfadfb68-9a35-4e84-8392-2468dcdcdf5a). The earlier [edge-addition examples](https://arxiv.org/abs/1911.05794) concern particular choices, not the limiting fraction in highly connected graphs.
- Run `python3 -B experiments/conjecture-lab/subtree-deletion/verify.py` from the repository root. The check passed with Python 3.12. It verifies the 20-vertex count table by integer Laplacian minors, and compares rational error bounds at `t=64`. It neither enumerates the large graph nor proves the asymptotic or block theorems.
- No external data are needed. The example was selected after examining several group sizes and neighbour counts. It is not a minimality claim. The limiting construction and the proof of the sign use explicit bounds independent of the example.

## Build

From [build/](build/) with TeX Live including TikZ:

```sh
latexmk -pdf -silent -interaction=nonstopmode -halt-on-error -pdflatex='pdflatex -no-shell-escape %O %S' -outdir=.. paper.tex
latexmk -silent -c -outdir=.. paper.tex
```

## Citation

```bibtex
@misc{conjectureLab2026deleting,
  author = {{Conjecture Lab}},
  title = {Deleting edges and mean subtree order},
  year = {2026},
  note = {Working paper, December 17},
  url = {https://github.com/Addes4/conjecture-lab/blob/main/preprints/Deleting-edges-and-mean-subtree-order-December-17-2026/paper.pdf}
}
```
