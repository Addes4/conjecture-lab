# [What survives aggregation?](paper.pdf)

**Family:** [001 · Compute verification from aggregate telemetry](../../CONTENTS.md#family-001)

**Date:** December 15, 2026

**Status:** Exploratory empirical preprint. Not peer reviewed.

We compare reporting rates, model-family transfer, reference measurements and abstention rules. The waveform superpositions are simulations. The separate four-GPU study uses contemporaneous device readings and does not measure the electrical feed of an entire facility.

## Supporting materials

- [Experiment runner and dashboard](../../compute-fingerprint/)
- [Data, source attribution and replication guide](../../compute-fingerprint/research/)
- [Companion mathematical note](../What-separate-meters-cannot-recover-December-15-2026/paper.pdf)

## Build

From `build/` run `latexmk -pdf -outdir=.. paper.tex` using TeX Live with `sourcesans` and `pgfplots`. The `fleet-results.tex` table is included; `fleet_study.py` regenerates a copy in `compute-fingerprint/research/`. The figures and text describe the frozen release.

## Citation

```bibtex
@misc{computeFingerprint2026aggregation,
  title = {What survives aggregation? Distinguishing training from inference using hardware telemetry},
  year = {2026},
  howpublished = {Compute Fingerprint research preprint},
  url = {https://github.com/Addes4/sidep/blob/main/preprints/What-survives-aggregation-December-15-2026/paper.pdf}
}
```
