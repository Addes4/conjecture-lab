# Finding problems with a finite witness

The [15 December 2026 screen](leads-2026-12-15.tsv.gz) is an index of leads,
not a list of certified open problems. Each row gives a collection, a source ID,
a binary search flag and a link. A `1` means the record mentions a mathematical
object and language consistent with a finite counterexample. It is not a
prediction that the claim is false. Some records only have titles; subjects
without good machine-readable collections are underrepresented.

| Collection | Input records | After status and ID filters | Finite-witness flag |
|---|---:|---:|---:|
| [Left to Solve](https://github.com/lefttosolve2/open-math-agents/tree/af464acf9a2ae3852e96a282d36fe76c9c0a5ff9/data) | 62,954 | 24,449 | 8,017 |
| [OpenConjecture](https://github.com/davisrbr/conjectures-arxiv/tree/d2e3afe62098611fabd7236998acc73f64e4b3b7/data/exports_month_live_20260712) | 3,520 | 3,520 | 993 |
| [ProofAtlas](https://proofatlas.ai/data/open-problems/top500-v36-status-5.json) | 500 | 485 | 235 |
| [Is it solved? — Posed](https://isitsolved.com/posed) | 5,913 | 5,913 | 2,558 |
| **Total** | **72,887** | **34,367** | **11,803** |

These are records, not distinct problems. The screen deduplicates source IDs
within each collection. A question can appear in several collections; two
formulations can have different IDs. The program excludes even pending full
claims from the [Left to Solve results feed](https://lefttosolve.com/api/solved),
but a result in one feed does not automatically remove the same question from
another. The OpenConjecture label is a model assessment. The Posed feed can
include a paper's restatement of a conjecture refuted in that very paper.

## How to reproduce

Inspect the frozen links offline, or build a new index with Python 3.11+.
Use a fresh directory for a new date. A previously populated directory is
reused. The Posed and Left to Solve results feeds change over time.

```sh
gzip -dc leads-2026-12-15.tsv.gz | head
python3 screen.py /path/to/private-cache /path/to/new-leads.tsv
```

SHA-256 of the **decompressed** TSV:
`88fad90913f4d5d7b5cc719b0ed1830a44f7fa860c66a6a11bd71871d5c7ba5d`.

The archive contains links and IDs, not the texts of the questions.
The Posed index is credited to [Is it solved?](https://isitsolved.com/)
(CC BY 4.0, accessed 15 December 2026). Left to Solve aggregates the
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures),
[Erdős Problems](https://www.erdosproblems.com/), [OEIS](https://oeis.org/),
[Open Problem Garden](https://www.openproblemgarden.org/), MathOverflow and
other sources; see its [source notice](https://github.com/lefttosolve2/open-math-agents/blob/af464acf9a2ae3852e96a282d36fe76c9c0a5ff9/NOTICE).

## Selection and prior work

The strongest candidates have a small, independently checkable witness:
a graph and two attainable charges with a missing intermediate charge, or two
nonisomorphic rooted trees with identical rational statistics. A prime search
that simply fails to find a representation below a cutoff is much less useful.

| Lead | Decisive check |
|---|---|
| [Iarochkin et al., Conjecture 9.5](https://arxiv.org/html/2612.19394v1#S9.Thmtheorem5) | Check the local degree constraints **and** the lower bound on the quota. The example in the paper with a gap at a smaller quota does not settle this statement. |
| [Lillo–Rosas, Conjecture 6.9](https://arxiv.org/html/2612.18870v1#S6.Thmthm9) | Restrict to single trees. The authors give a collision for forests and [report no collision through order 26 for trees](https://github.com/adrianlillo/record_symmetric_function). |
| [Cooper–Liming–Whitlatch, Question 1](https://arxiv.org/abs/2612.12450) | The signing argument already appears in [Schubr's December 10 note](https://doi.org/10.5281/zenodo.25029165). |
| [Allie et al., Conjecture 4.4](https://arxiv.org/abs/2611.27685) | [Counterexamples are already recorded](https://zenodo.org/records/24519729). |
| [MathOverflow 518368](https://mathoverflow.net/q/518368) and [518349](https://mathoverflow.net/q/518349) | The absence of a posted answer is misleading: [He treats both](https://doi.org/10.5281/zenodo.24767668). |
| [OEIS A396949](https://oeis.org/A396949) | The cubic-log conjecture has been refuted. [Dutta, p. 4](https://oeis.org/A396949/a396949.pdf) separately asks for a relative asymptotic and secondary terms. |
