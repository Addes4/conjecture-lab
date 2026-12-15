# Experiments and replication

These directories contain the measurements, analysis programs and checks behind the research. Start with the study question. Each guide distinguishes the evidence available locally from data collection that needs outside resources.

| Research question | Evidence and limits | Reproduce |
| --- | --- | --- |
| [Can aggregate telemetry identify a training job?](../CONTENTS.md#family-001) | Recorded GPU activity and simulated waveform mixtures. The four-board comparison uses two hardware allocations. | [Data and methods](compute-fingerprint/research/) · [Saved measurements check](compute-fingerprint/check_spread.py) |
| [Can related contracts predict costly trades?](../CONTENTS.md#family-002) | Observations from 60 one-hour sessions. The study simulates execution under several queue assumptions. | [Data and refit](market-paradox/maker/) · [Independent check](market-paradox/maker/audit.py) |
| [How much tissue fixes an orientation?](../CONTENTS.md#family-003) | Finite comparisons and simulated cuts in eight tumors. The visual reference points were estimated by an AI assistant. | [Reproduction protocol](tissue-atlas/research/REPORT.md#reproduction) · [Check the saved results](tissue-atlas/orientation/build/check_results.py) |

## Quick checks

From the repository root, use Python 3 and a current Node.js release.

```sh
python3 experiments/compute-fingerprint/check_spread.py
python3 experiments/market-paradox/maker/audit.py
python3 experiments/tissue-atlas/orientation/build/check_results.py
node --test experiments/tissue-atlas/atlas.test.mjs experiments/tissue-atlas/research/research.test.mjs
```

The telemetry check reports the paired contrast in 48 blocks. The market audit recomputes demand scores and the economic comparison from saved data. The tissue audit checks the deletion calculations and crop summaries. The registration tests cover synthetic transformations, saved observations and information leakage. These checks do not collect new measurements or establish generalization to new populations.
