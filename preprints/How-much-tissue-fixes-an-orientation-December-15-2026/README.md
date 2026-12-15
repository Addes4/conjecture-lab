# [How much tissue fixes an orientation?](paper.pdf)

**Proposed question:** How much evidence fixes a tissue section's orientation when a slide is incomplete?

**Date:** December 15, 2026

**Status:** Working paper. The deletion formula is proved for fixed regional contributions and a finite list of rivals. The experiments are exploratory and not peer reviewed.

When sections are nearly symmetric, the wrong orientation can have the better outline. This paper separates two questions: how much fixed evidence supports one orientation, and whether a registration algorithm still works after the underlying tissue is cropped and all features are recomputed.

The median molecular deletion radius was 0.491 versus 0.050 for shape at the same molecular fit. After refitting on simulated diagonal cuts, local votes were within 10° of the visual reference in 107/112 trials versus 46/112 for a global molecular compass. The radius was **not** a reliable acceptance threshold: all five adjacent-pair errors over 10° occurred despite a radius above 0.35. These tests use eight tumors, not 112 independent specimens. The finite comparison concerns large rotations, not all possible errors.

## Provenance and verification

A human specified the registration problem and research direction. An AI coding assistant designed and implemented the analyses, visually estimated the four H&E fiducials per plane from resized images, and wrote the manuscript. Those marks were not adjudicated by human readers. The public source studies supplied the measurements and original regional annotations. The orientation-limited control and radius-versus-refit comparison were added after observing failures.

The editor independently reproduced both grids and witness files and checked the LP comparisons and the 107/112 versus 46/112 counts on the earlier package. That check does not cover subsequent manuscript revisions or the refit audit. An independent agent identified a small-gap counterexample to the first numerical implementation: with masses `(0.5, 0.5)` and gaps `(0.01, 1e-14)`, it erased 0.5 rather than 1. The revised solver counts the weakest retained contributions against the available negative score, with explicit handling of one-sided gaps. Recomputing both grids changed none of the 192 radii by more than `7e-16`. The proposition is a paper proof using fractional knapsack and weak duality; no formal proof assistant was used. The empirical results are not a claim of clinical validity or priority for kernel registration.

Fast offline check from the root: `python3 -B experiments/tissue-atlas/orientation/build/check_results.py`. For the independent LP comparison use `uv run --no-project --with numpy --with scipy python -B experiments/tissue-atlas/orientation/build/verify.py`. The first command checks saved results, not score generation; the second checks the solver, not the scientific validity of the landmarks. Full commands and tested tolerances follow below.

## Supporting materials

- [Study, datasets, limitations and references](../../experiments/tissue-atlas/research/REPORT.md) · [Illustrated results](../../experiments/tissue-atlas/research/Tissue-Atlas.pdf) · [Research code](../../experiments/tissue-atlas/)
- [475 rivals](../../experiments/tissue-atlas/orientation/certificates.csv) · [Coarse witnesses](../../experiments/tissue-atlas/orientation/witnesses.json) · [2,997 rivals](../../experiments/tissue-atlas/orientation/certificates-dense.csv) · [Dense witnesses](../../experiments/tissue-atlas/orientation/witnesses-dense.json)
- [Tumor crop trials](../../experiments/tissue-atlas/research/oblique.csv) · [External cortex check](../../experiments/tissue-atlas/research/cortex.csv) · [Marker exclusion](../../experiments/tissue-atlas/research/cortex-redacted.csv)
- [Pair-level refit audit](../../experiments/tissue-atlas/orientation/refit-pairs.csv) · [All associations and leave-one-tumor-out ranges](../../experiments/tissue-atlas/orientation/refit-audit.csv)

The witnesses give the amount removed from each zero-based moving-region index. The reference is always the local molecular-vote pose, including when testing the shape score. A zero radius means a tested rival ties or beats that pose before deletion. A large radius does **not** imply that a physical cut of the same size is harmless.

## Build

From the repository root run the offline check first:

```sh
python3 -B experiments/tissue-atlas/orientation/build/check_results.py
```

The check uses only the standard library. It verifies saved witness totals, nested-grid monotonicity and the main trial summaries. Expected: dense medians `0.491077` and `0.049734`, `107/112` and `46/112` angle successes, five adjacent errors above 10° despite a radius above 0.35, and `80.8%` versus `60.1%` cropped cortex agreement. It does not reconstruct the score matrices.

For full certificate reproduction, use TeX Live with `latexmk`, `lmodern` and `pgfplots`, recent Node.js, Python, NumPy and SciPy. A CPU suffices. The commands regenerate the local tables from the included study panel without downloading raw tissue data.

```sh
uv run --no-project --with numpy python experiments/tissue-atlas/orientation/build/certify.py
uv run --no-project --with numpy python experiments/tissue-atlas/orientation/build/certify.py --dense
uv run --no-project --with numpy --with scipy python -B experiments/tissue-atlas/orientation/build/verify.py
uv run --no-project --with scipy python -B experiments/tissue-atlas/orientation/build/refit_audit.py
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=.build-orientation preprints/How-much-tissue-fixes-an-orientation-December-15-2026/build/paper.tex
```

`certify.py` obtains regional features from the released registration code. It calculates the minimum fractional deletion by sorting and checks primal and dual values for every rival. `verify.py` compares 200 randomized seven-rival instances with 1,400 independent HiGHS linear programs and checks that enlarging the competitor set cannot increase a certificate. The manuscript's tables and figure describe the frozen release. The [full reproduction instructions](../../experiments/tissue-atlas/research/REPORT.md#reproduction) cover the separate refitting and cross-tissue experiments.

**Verification record.** The offline check, both generation commands, the LP comparison, the refit audit and the PDF build passed locally. Tested with Node 26, Python 3.13, NumPy 2.5.5, SciPy 1.18.1 and TeX Live 2026. The dense and coarse sweeps use 2,997 and 475 rivals per pair. Witness feasibility and duality are checked at absolute tolerance `1e-10`; the independent randomized LP check uses `1e-8`. Fifteen scale and tie checks passed. The largest saved duality discrepancy was below `1e-15`. These are floating-point checks, not validated interval arithmetic. The initial repository catalogue check reports an unmatched paper pending editorial indexing.

## Citation

```bibtex
@misc{tissueAtlas2026orientation,
  title = {How much tissue fixes an orientation? Finite-pose deletion certificates and local molecular voting for serial spatial transcriptomics},
  year = {2026},
  howpublished = {Tissue Atlas research preprint},
  url = {https://github.com/Addes4/sidep/blob/main/preprints/How-much-tissue-fixes-an-orientation-December-15-2026/paper.pdf}
}
```

For data reuse, credit [Andersson et al.](https://doi.org/10.1038/s41467-021-26271-2) and the [HER2ST release, CC BY 4.0](https://doi.org/10.5281/zenodo.4751624), and [Maynard et al.](https://doi.org/10.1038/s41593-020-00787-0) and [spatialLIBD](https://research.libd.org/spatialLIBD/).
