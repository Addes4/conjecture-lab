# Research replication guide

This directory keeps the primary measurements, pre-analysis notes and results
separate from the feasibility pilots. `PROTOCOL.md` specifies the H200 study,
rank stopping test and three-device validation. `AGGREGATION.md`, `TRANSPORT.md`
and `FLEET.md` define later experiments. These are local notes, **not** externally
registered protocols. `sensitivity.py`, `reference_study.py`, `invariant.py` and
`panel_audit.py` are post-hoc checks. No model result certifies a violation.

## Run without cloud access

From `compute-fingerprint/`, use Python 3.12 with the checked-in uv lock.
`uv sync --group research` includes scikit-learn, SciPy and PyArrow. Run commands
using `.venv/bin/python` (or `uv run --group research python`):

```sh
uv sync --group research
.venv/bin/python -m unittest -v
.venv/bin/python verify_results.py
```

`verify_results.py` regenerates the bundled analyses in a scratch directory
and checks equality to the saved JSON, including individual predictions.
This is intentionally exact for the pinned environment; floating-point
results may differ on other builds. Use `--published` to include the
optional published-feature check once the Parquet files are present.
To write new results in place rather than checking the snapshot:

```sh
.venv/bin/python meter_study.py
.venv/bin/python codec_study.py
.venv/bin/python sensitivity.py
.venv/bin/python mixture_study.py
.venv/bin/python transport.py
.venv/bin/python reference_study.py
.venv/bin/python invariant.py
.venv/bin/python panel_audit.py
.venv/bin/python interference.py
.venv/bin/python transfer.py
.venv/bin/python machine.py
.venv/bin/python fleet_study.py
.venv/bin/python geometry.py
.venv/bin/python sketch.py
.venv/bin/python dashboard.py --export Compute-Fingerprint.html
```

These commands use the bundled data and overwrite only derived JSON or the
specified export. The fixed-feature comparison `meter_study.py --published`
additionally needs the two public Parquet files below; `published.json` is
already included. See the [empirical preprint](../../preprints/What-survives-aggregation-December-15-2026/)
and [mathematical companion](../../preprints/What-separate-meters-cannot-recover-December-15-2026/)
for typesetting instructions. The prose and figures report the frozen
experiments; the LaTeX is not a live template for arbitrary replacement data.

## File map and interpretation

**First campaign.** `h200.npz` holds an array `frames[1610,125,9]` and keys
`ids`, `task`, `variant`, `model`, `group`, `sha256`, `revision`. No raw
waveforms are included. Each 40 ms frame contains a signed mean followed by
eight reductions in mean square. `probe.py` defines that transform, and
`packets()` produces payloads with one or five channels. These are AC signal
statistics, never power in watts or energy in joules. `meter.json` has nine
meter/rate combinations × five causal prefix lengths. `replay.json` holds
the 5 Hz five-scale measurements and out-of-fold votes for each capture.
The actual bit-packer lives in `codec.py`; `codec.json` evaluates decoded data.
`sensitivity.json` is exploratory. The `balanced` field always uses all
positive and negative denominators; for selective rules it counts abstentions
as neither detected nor cleared, not as correct calls.

**Stopping.** `stopping.json` uses a separate four-lineage fit; these votes
are not those of the primary leave-one-lineage-out model. The two ranks are
for inference then training. The nine reference lineage maxima span all five
looks. The running maximum cannot exceed the true-class test lineage maximum,
which gives the conservative rank argument under exchangeable lineage blocks.
Ranks do not establish exchangeability or optional stopping validity beyond
those five looks. The estimator is a group-maximum split rank test, not a
reproduction of hierarchical conformal prediction or an e-process.

**First simulation.** Each `mixtures/*.npz` represents one model. The axes of
`direct` and `shortcut` are [size, condition, focal index, packet, scale].
Sizes 1/2/4/8; conditions inference/full/LoRA. `direct` measures the averaged
waveform, while `shortcut` sums separately measured detail energies divided
by N². Each panel reuses some recordings. `mixture.json` gives binary and
ranking scores. `audit.json` measures the dropped cross terms and checks
reference panels for donor overlap. The counterfactual rankings are not
available to an inspector who sees only one unknown trace.

`interference.py` tests a mathematical explanation for this mismatch. Under
independent centered sources with common within-band covariance C, effective
dimension is `r = tr(C)² / tr(C²)` and relative RMS error is
`sqrt(2 * (1 - 1/N) / r)`. Unlike the descriptive panel audit, the law uses
only inference and divides by the bank-wide mean shortcut measurement.
`interference.json` contains independent-bank predictions for the second
corpus, and a same-bank descriptive check on the first. This is a forecast of
measurement error, **not** accuracy. The forecast does not require the
measurements to be Gaussian. The argument and counterexample are in the PDF.

**Second campaign.** `replication.npz` contains two ten-trace banks each for
five model sizes, plus 100 non-AI controls. Array axes: [subject-bank, size,
condition, focal index, frame, scale], with adjacent banks belonging to the
same subject. Conditions are inference and training. At 25 Hz these frames
retain 125 packets per panel. The first scale is bandwidth-limited differently
from the first dataset. `transport.json` separates cross-campaign transfer
from within-campaign refitting. `reference.json` checks sensor gain shifts,
the reference size, contamination and wrong-model enrollment. For each
contamination fraction or reference size, ten circular offsets vary which
recordings enter the reference. They are not independent samples. The
wrong-subject test excludes both subjects from fitting. No model identifier,
time index or label is supplied as a classifier feature.

**Exploratory invariants.** `invariant.json` includes centered log-ratios to
remove common amplitude scaling. The `scalar` heuristic compares the ratio
of mean fourth to second scale energy with a clean reference, thresholded at
a 5% increase. This ratio was chosen after inspecting the second campaign.
At eight sources it scored 96.5% there and 49.4% on the first corpus with
spare single-source references. Neither the operating conditions nor the
reference construction are identical. It is an example of a tempting rule
that should not be treated as a universal fingerprint.

**Controlled GPUs.** `validation/*.json.gz` are nine measured NVIDIA sessions,
each with 42 complete runs. `transfer.json` contains the fixed detector,
coarsening, warmup and holdout comparisons. In transfer keys such as
`relative-20-800`, `20` is the number of native samples removed from the
start, `800` the reporting interval in ms. Only complete blocks are used.
The publications' reported rates and these synthetic token workloads use
different populations, labels and sensors.

`machine.json` is a negative control. Each reading becomes a bit indicating
whether it equals its predecessor; each channel becomes a single repeat
fraction. Hold out both the entire seed and the entire family. On 144 matched
traces these four fractions identify the three device types in 109 cases,
but the binary task in only 82. Repetition alone cannot distinguish sensor
refresh, digital rounding and genuine workload steadiness.
[NVML documentation](https://docs.nvidia.com/deploy/nvml-api/latest/api/group__nvmlDeviceQueries.html)
describes a one-second average for the power API on newer architectures,
with instantaneous readings on GA100. The
[utilization interval](https://docs.nvidia.com/deploy/nvidia-smi/index.html)
is product-dependent; a 100 ms poll is not a new independent observation.

`fleet-L4.json.gz` and `fleet-H100.json.gz` contain only aggregate readings
for the simultaneous four-device campaign. `fleet.json` contains those
traces in column order and scores with the same run order. The two four-field
views use power sum and means of utilization and memory activity, plus either
mean clock or population standard deviation of GPU utilization. Unlike the
analog superpositions, these are contemporaneous measurements, but on
separate boards' internal sensors with potentially asynchronous refresh.

## Reconstructing the source archives

These steps are optional. The following download command is only for the
small published tables. It does not fetch the original 157 GB.

```sh
hf download simgar/h200-power-workload-traces-10MHz_5s features_930.parquet features_adv_680.parquet --repo-type dataset --revision bcd3f8dd7873e481d0467cccfb09fb8e6ce89568 --local-dir runs/h200
hf datasets info simgar/h200-power-workload-traces-10MHz_5s --expand siblings --revision bcd3f8dd7873e481d0467cccfb09fb8e6ce89568 --format json > runs/h200/files.json
.venv/bin/python meter_study.py --published
```

To rebuild everything, use a separate copy of the project with an empty
`runs/packets/`, `research/mixtures/` and `research/validation/`, without the
generated fleet or replication archives. The following named Modal entrypoints
use **billable** resources. Use an authenticated CLI and run from the project
directory. They do not deploy a permanent service.

1. `modal run modal_probe.py` streams the 1,610 originals into ephemeral CPU
   containers. `.venv/bin/python corpus.py` checks one-to-one table joins,
   the Parquet hashes and uniqueness of raw file digests and saves `h200.npz`.
2. `modal run modal_aggregate.py` re-reads the 510 relevant waveforms for the
   linear superpositions and checks their SHA-256 against the original pass.
   This is necessary because scalar energies alone cannot recover cross terms.
3. `modal run modal_external.py` retrieves the Zenodo index and replication
   tar, checks both published archive digests and all 300 indexed SHA-256s,
   and returns only derived features. Alternatively put `dataset.tar` and
   `results-replication.tar` in `runs/zenodo/` and run
   `.venv/bin/python external_data.py` locally. Data are read from named tar
   members; nothing in the archive is executed.
4. `modal run modal_validation.py` launches three seeds on each of L4,
   A100-40GB and H100. `modal run modal_fleet.py` requests two four-device
   allocations. Telemetry is measured, not deterministic. Seeds fix the
   experimental design, not GPU power management, temperature or contention.

## Attribution and reading

The arXiv literature-search tools were used to retrieve papers and check
methods. All derived public recordings and their transformations described
above are redistributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
No endorsement by the dataset authors is implied.

- Simone Gargiulo, [H200 GPU Power-Draw Workload Traces (10 MHz, 5 s)](https://huggingface.co/datasets/simgar/h200-power-workload-traces-10MHz_5s),
  CC BY 4.0. Gargiulo & Kulp, [Workload Identification with Physical Side Channels for AI Governance](https://arxiv.org/abs/2609.00309).
- Tom Kimpson, [NVIDIA H200 NVL current traces of GPU training, inference and non-AI workloads, with training episodes hidden in declared serving](https://doi.org/10.5281/zenodo.23521636),
  CC BY 4.0, replication subset. [Verifying Declared AI Workloads from GPU Supply Current](https://arxiv.org/abs/2611.29982).
- Rahman & Tajdari, [Detecting Hidden ML Training With Zero-Overhead Telemetry](https://arxiv.org/abs/2606.19262); de Almeida, [Can GPU Telemetry Verify LLM Training?](https://openreview.net/forum?id=ijQ3McYMks).
- Kimpson, Baker & Graham, [Detecting AI Training in Datacentre Power](https://arxiv.org/abs/2610.30182).
- Lee, Barber & Willett, [Distribution-free inference with hierarchical data](https://arxiv.org/abs/2306.06342). Ramdas et al., [Game-Theoretic Statistics and Safe Anytime-Valid Inference](https://doi.org/10.1214/23-STS894).
- Howe & Percival, [Wavelet Variance, Allan Variance, and Leakage](https://tf.nist.gov/general/pdf/1070.pdf); Kuduvalli et al., [Synthetic aperture radar signal data compression using block adaptive quantization](https://ntrs.nasa.gov/citations/19950008176). These motivated the multiscale summary and codec; the implementations are different.
- Litwin-Kumar et al., [Optimal Degrees of Synaptic Connectivity](https://www.columbia.edu/cu/neurotheory/Larry/KumarNeuron17.pdf), Eq. 9; Chun et al., [Estimating Dimensionality of Neural Representations from Finite Samples](https://arxiv.org/abs/2509.26560). The effective dimension here is an indirect prediction parameter, not their sample covariance estimator.
- Scharf & Friedlander, [Matched Subspace Detectors](https://doi.org/10.1109/78.301849). The exploratory `geometry.py` uses a nuisance line rather than a likelihood-ratio test. Off-line distance improved the AUC against both inference conditions from 0.418 (nearest endpoint) to 0.655. Transferring a nominal 5% rank cutoff from unrelated hardware and families flagged 19/96 allowed trials: exchangeability is not credible here.
