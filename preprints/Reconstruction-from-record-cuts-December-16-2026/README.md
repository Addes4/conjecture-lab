# [Reconstructing rooted trees from expected bonsai counts](paper.pdf)

**Author:** Conjecture Lab

**Date:** December 16, 2026

Give the vertices of a rooted tree a uniformly random ordering. Cut the parent edge of each nonroot vertex whose label exceeds those of all its ancestors. Do the *average numbers of pieces of each size* tell us which tree we started with?

[Lillo and Rosas, Conjecture 6.9](https://arxiv.org/html/2612.18870v1#S6.Thmthm9) asks for every rooted tree. The paper gives a partial answer. With a fixed number $L$ of leaves, the proposed fraction of exceptions among unlabelled trees of order $n$ is at most $2^{O(L^2)}/n^2$. The competitors are arbitrary rooted trees. Replacing every edge by a sufficiently long path also gives a tree identifiable against all competitors, for every original branching pattern.

The proof takes differences of consecutive expected counts. Unary vertices cancel, leaving rational functions of the component size. Their poles and changes recover large levels, then a rounded tree and enough information to undo the rounding under separation hypotheses. The bounds are large: the sufficient threshold (11) already has 71 decimal digits for three leaves. If **both** inputs are uniform subdivisions by the same factor, Proposition 4.2 gives the smaller sufficient bound $2L(L+1)+2$. Proposition 2.2 also proves identification when only the initial path is made sufficiently long.

**Status:** Preprint under review. [Full Lean verification](../../lean/bonsai-rigidity/PROGRESS.md) of the stated results is required before publication. The structural, counting and algorithmic conclusions are not yet formally established end to end. The unrestricted conjecture remains open here.

## Citation

```bibtex
@misc{conjectureLab2026bonsai,
  author = {{Conjecture Lab}},
  title = {Reconstructing rooted trees from expected bonsai counts},
  year = {2026},
  note = {AI-generated preprint, December 16},
  url = {https://github.com/Addes4/sidep/blob/research/bonsai-rigidity/preprints/Reconstruction-from-record-cuts-December-16-2026/paper.pdf}
}
```

## Provenance and verification

A collaborating AI agent derived the segment recurrence, the near-pair family, the structural reconstruction and counting arguments, and the candidate-level algorithm. The lead research agent selected the question during an open-problem screen, checked the derivations, developed the translated-numerator and congruence proofs, treated equal-factor edge subdivisions, and wrote the manuscript, Lean files and compressed comparison. Other AI agents separately examined the rational identities, level separation and one-close-pair proof. Their suggestions included recovering the remaining branch from the order, retaining the possibility of a vanishing rounded stem, using two formal variables, and counting by independent linear constraints. The variation checks adapt an independent audit calculation. The owner set the research direction and requested formal checking, reproducible evidence and readable manuscripts. No human proof validation, priority or external refereeing is claimed.

**Prior work.** The question, record model, pruning recurrence and reported census through order 26 come from [Lillo–Rosas v1](https://arxiv.org/abs/2612.18870v1) and their [results](https://github.com/adrianlillo/record_symmetric_function/blob/main/hooks/RESULTS.md). [Remark 7.8](https://arxiv.org/html/2612.18870v1#S7.Thmthm8) gives equation (2) and leaf recovery for order at least three. The paper treats order two directly and goes on to recover the initial level, maximum child order and its multiplicity, and high-level counts. We did not repeat the authors' census. The bivariate rooted subtree polynomial and its irreducibility and completeness are due to [Burghart, Lemma 6, Theorem 9 and Proposition 12](https://arxiv.org/html/2302.08394v3) ([journal version](https://doi.org/10.37236/11975)). External manuscripts and datasets are not redistributed.

**Failed approaches and limitations.** [Exploratory notes and search code](https://github.com/Addes4/sidep/tree/0d58f8b386dc92e8b8004bccb4011985a702ab8e/experiments/conjecture-lab/record-trees) record unsuccessful searches for exact collisions. Grafting a pair of forests with matching marked polynomials can destroy equality. Four targeted transformations gave no modular match on the recorded inputs through order 18, not an exhaustive search at the output orders. The infinite pairs of Proposition 3.1 agree from size 3 upwards but differ at 1 and 2. After these attempts, the investigation turned to the positive reconstruction question. Several nearby endpoints can still be lost in a single rounding step. Neither an unrestricted result for every tree nor an asymptotic statement for a uniformly random tree with unrestricted leaf count follows.

**Formal verification.** The [statement map](../../lean/bonsai-rigidity/README.md) gives the clean build instructions, declarations and limitations. Lean verifies finite uniform labellings and record cuts, the integral identity, the near pairs of Proposition 3.1, polynomial completeness, segment algebra and two steps in the reconstruction proof. The [remaining obligations](../../lean/bonsai-rigidity/PROGRESS.md) include the full identification, counting and algorithmic theorems.

**Fast check.** From [experiments/conjecture-lab/bonsai-rigidity/](../../experiments/conjecture-lab/bonsai-rigidity/README.md) run:

```sh
python3 -B verify.py
```

Expected and observed: 7,813 shapes through order 12 checked against pruning, 257,511 direct labellings through order 7, 1,361 pairs tested before and after subdivision, 96 partial-fraction checks and near pairs through order 62. A separate comparison on two trees of order $1+8\cdot10^{80}$ found an unequal first difference at $10^{80}$ after nine samples.

**Further checks.** In the same directory run `python3 -B variation.py`. Exact elimination through order 12 checked 45,733 orbit columns. The order-14 range gave 3,652 tied-level comparisons, 1,188 zero-branch comparisons and 952 zero-leaf comparisons, with no unexpected coincidences. Both scripts use the Python standard library and a single CPU. The [experiment guide](../../experiments/conjecture-lab/bonsai-rigidity/README.md) explains the scope of the samples and the distinction between the implemented pairwise comparison and the theoretical inverse algorithm.

## Build

From [build/](build/), with TeX Live including TikZ:

```sh
latexmk -pdf -silent -interaction=nonstopmode -halt-on-error -outdir=.. paper.tex
latexmk -silent -c -outdir=.. paper.tex
```
