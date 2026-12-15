# Experiments and replication

These directories contain the measurements, analysis programs and checks behind the research. Start with the study question. Each guide distinguishes the evidence available locally from data collection that needs outside resources.

| Research question | Evidence and limits | Reproduce |
| --- | --- | --- |
| [Can aggregate telemetry identify a training job?](../CONTENTS.md#family-001) | Recorded GPU activity and simulated waveform mixtures. The four-board comparison uses two hardware allocations. | [Data and methods](compute-fingerprint/research/) · [Saved measurements check](compute-fingerprint/check_spread.py) |
| [Can the wrong tissue orientation produce better overlap?](tissue-atlas/research/REPORT.md) | Exploratory spatial registration study with visually estimated reference landmarks. | [Study design](tissue-atlas/) · [Reproduction protocol](tissue-atlas/research/REPORT.md#reproduction) |

## Quick checks

From the repository root, use Python 3 and a current Node.js release.

```sh
python3 experiments/compute-fingerprint/check_spread.py
node --test experiments/tissue-atlas/atlas.test.mjs experiments/tissue-atlas/research/research.test.mjs
```

The first command reports the paired contrast in 48 blocks. The tests exercise synthetic transformations, analysis on saved data and checks against information leakage. These checks do not collect new measurements or establish generalization to new populations.
