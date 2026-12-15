# [What survives aggregation?](paper.pdf)

**Family:** [001 · Compute verification from aggregate telemetry](../../CONTENTS.md#family-001)

**Date:** December 15, 2026

**Status:** Exploratory empirical preprint. Not peer reviewed.

We compare reporting rates, model-family transfer, reference measurements and abstention rules. The waveform superpositions are simulations. The separate four-GPU study uses contemporaneous device readings and does not measure the electrical feed of an entire facility.

## Provenance and verification

An AI research agent designed the comparisons, implemented the experiments and drafted the manuscript under human direction. The public record does not establish independent human review. An editorial check recomputed the matched contrast from the saved measurements without collecting new data.

From the repository root, run `python3 experiments/compute-fingerprint/check_spread.py`. Expect 48 of 48 matched comparisons and median changes of 14.03 and 0.73 percentage points. The measurements come from two hardware allocations.

## Supporting materials

- [Experiment code and tests](../../experiments/compute-fingerprint/)
- [Data, source attribution and replication guide](../../experiments/compute-fingerprint/research/)
- [Companion mathematical note](../What-separate-meters-cannot-recover-December-15-2026/paper.pdf)

## Build

From `build/` run `latexmk -pdf -outdir=.. paper.tex` using TeX Live with `sourcesans` and `pgfplots`. The `fleet-results.tex` table is included; `fleet_study.py` regenerates a copy in `experiments/compute-fingerprint/research/`. The figures and text describe the frozen release.

## Citation

```bibtex
@misc{computeFingerprint2026aggregation,
  title = {What survives aggregation? Distinguishing training from inference using hardware telemetry},
  year = {2026},
  howpublished = {Compute Fingerprint research preprint},
  url = {https://github.com/Addes4/sidep/blob/main/preprints/What-survives-aggregation-December-15-2026/paper.pdf}
}
```
