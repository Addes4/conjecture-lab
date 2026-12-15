# Research manuscript collection

[**Read the overview PDF**](overview.pdf) · [Release history](history.md)

## Manuscript map

<a id="family-001"></a>

### 001. Compute verification from aggregate telemetry

**Statistical signal processing · Machine learning · AI governance**

Can an observer distinguish training from inference without access to model weights, code, or user data? This family studies what a meter preserves, what happens when many workloads share a measurement, and which errors survive a change in hardware.

#### [What survives aggregation?](preprints/What-survives-aggregation-December-15-2026/paper.pdf)

A measurement study of 1,910 public GPU-current traces, 378 single-GPU runs and 192 simultaneous four-GPU trials. Summing the outputs of nonlinear meters did not reproduce measuring a shared signal. The direction of the bias changed across two recording campaigns. In a physical four-GPU test, heterogeneous inference was often more conspicuous than training.

[Manuscript and citation](preprints/What-survives-aggregation-December-15-2026/) · [Experiments](compute-fingerprint/) · [Data and replication](compute-fingerprint/research/) · [Offline dashboard](compute-fingerprint/Compute-Fingerprint.html)

#### [What separate meters cannot recover](preprints/What-separate-meters-cannot-recover-December-15-2026/paper.pdf)

For a quadratic meter, individual source energies determine an interval of possible aggregate energies. We give its sharp endpoints, a minimax reconstruction bound, and a second-moment law under independent centered sources. A two-source calibration predicts the relative size of the omitted cross terms at larger source counts. This is a statement about measurement error, not an accuracy guarantee for a classifier.

[Manuscript and citation](preprints/What-separate-meters-cannot-recover-December-15-2026/) · [Scaling experiment](compute-fingerprint/interference.py) · [Numerical results](compute-fingerprint/research/interference.json)
