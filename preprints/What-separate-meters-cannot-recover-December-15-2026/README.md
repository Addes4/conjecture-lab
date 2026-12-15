# [What separate meters cannot recover](paper.pdf)

**Family:** [001 · Compute verification from aggregate telemetry](../../CONTENTS.md#family-001)

**Date:** December 15, 2026

**Status:** Mathematical working note. Proofs written in ordinary mathematics; no formal proof-checking claim.

The note applies linkage geometry and covariance effective dimension to the missing cross terms of distributed quadratic meters. It derives an exact integer allocation rule for a particular hybrid estimator and tests the proposed allocation using measured-trace superpositions.

## Supporting materials

- [Empirical preprint](../What-survives-aggregation-December-15-2026/paper.pdf)
- [Error forecast](../../compute-fingerprint/interference.py) and [results](../../compute-fingerprint/research/interference.json)
- [Sketch allocation](../../compute-fingerprint/sketch.py), [conditional risks](../../compute-fingerprint/research/sketch.json) and [numerical checks](../../compute-fingerprint/test_research.py)
- [Reproduction instructions and data licenses](../../compute-fingerprint/research/)

## Build

From `build/` run `latexmk -pdf -outdir=.. paper.tex` using TeX Live.

## Citation

```bibtex
@misc{computeFingerprint2026meters,
  title = {What separate meters cannot recover: Geometry, interference and sketch allocation for quadratic telemetry},
  year = {2026},
  howpublished = {Compute Fingerprint mathematical note},
  url = {https://github.com/Addes4/sidep/blob/main/preprints/What-separate-meters-cannot-recover-December-15-2026/paper.pdf}
}
```
