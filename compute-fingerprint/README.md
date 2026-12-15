# Compute Fingerprint

Can a shared meter distinguish training from inference? **Where the meter
sits matters.** In one eight-source simulation, adding already-measured
signatures gave 87.6% balanced accuracy. Applying the same meter to the combined
waveform gave 60.6%. A second recording campaign reversed the direction of
the bias. A matched reference helped, but only while it stayed representative.

- Open **[Compute-Fingerprint.html](Compute-Fingerprint.html)** in a modern
  browser. It works offline, with the measurements and scores embedded. Try
  **Research → Shared meter** and **Research → Reference test**. Switch the
  sensor gain to −10% to see the false alarms.
- Read the **[illustrated report](../preprints/What-survives-aggregation-December-15-2026/paper.pdf)**,
  the [mathematical companion](../preprints/What-separate-meters-cannot-recover-December-15-2026/paper.pdf) and the
  **[research replication guide](research/README.md)** for assumptions, code,
  provenance and limits. The shared-current panels combine measured traces
  digitally. The separate **Four GPUs** tab shows 192 real concurrent trials
  on L4 and H100 allocations.
- The Python runner below generates new labeled studies; its dashboard
  includes the original feasibility pilots and the separate research views.

To serve locally without installing PyTorch or downloading any weights:

```sh
cd compute-fingerprint
uv run --no-project --with numpy python dashboard.py
```

Open <http://127.0.0.1:8765>. The server binds to loopback and serves only its
dashboard and the selected studies. The hardware selector switches studies.
Change either run, sensor, domain or interval in **Explorer**. Switch the evidence
panel between A and B, then play or scrub through the readings. The decision
describes the selected prefix, so later observations can reverse it. **Benchmark**
also evaluates a stopping rule that locks in the first eligible crossing. Export
the raw capture or the complete evaluation as JSON from the header.
Regenerate the self-contained file with
`uv run --no-project --with numpy python dashboard.py --export Compute-Fingerprint.html`.
The Research tab always describes the bundled fixed studies; switching the
Explorer study does not rerun those experiments.

## What happened in the two pilots?

The included `gpu-pilot.jsonl` (NVIDIA L4) and `pilot.jsonl` (Apple M5 CPU)
each have 22 measured runs at 100 ms, 11.2 seconds per run. Each contains 8
training or fine-tuning runs, 8 inference or generation runs and 6 controls.
The L4 used a base batch of 2,048; the M5 used 128. Their sensors, batches and
software differ. These are separate pilots, not a comparison of device quality.

**A familiar model family made the L4 task look much easier.** At full duration
and native resolution, the HMM got 14 of 16 neural runs right when fitted on
the same family with another seed, but only 2 of 16 when the entire family
was held out. In the latter case it made four misses and two false alarms and
abstained eight times. The reference uses fewer fit runs, and there are only
two seeds per family. These counts are descriptive, not an estimate of
inspection accuracy.

Full-duration AR(1), holding out the target family:

| Device | Interval | Correct / 16 | Training detected / 8 | Misses / 8 | False alarms / 8 | Abstained / 16 | Controls rejected / 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| L4 | 100 ms | 6 | 0 | 4 | 0 | 6 | 3 |
| L4 | 200 ms | 6 | 0 | 4 | 0 | 6 | 4 |
| L4 | 400 ms | 6 | 0 | 4 | 0 | 6 | 4 |
| L4 | 800 ms | 6 | 0 | 4 | 0 | 6 | 4 |
| M5 | 100 ms | 9 | 3 | 4 | 2 | 1 | 1 |
| M5 | 200 ms | 8 | 3 | 3 | 2 | 3 | 3 |
| M5 | 400 ms | 6 | 1 | 3 | 0 | 7 | 3 |
| M5 | 800 ms | 7 | 2 | 1 | 1 | 7 | 4 |

The L4's zero false alarms came with **no training detections**. For example,
MLP training run 020 was called inference, while GRU training run 002 was
rejected as unfamiliar. Restricting evaluation to matched full training and
batch inference, the L4 AR(1) got 2 of 8 right at 100 ms. On the M5, coarser
sampling increased abstentions without a monotonic drop in correct calls.
M5 scientific control 001 had a timing deviation of 97.8 ms, almost a full
period; treat its spectrum with particular caution. No neural run in either
pilot had a deviation above 25 ms.

## Collect a study

Use Python 3.12 and [uv](https://docs.astral.sh/uv/). The capture tools need
PyTorch and psutil; analysis and the dashboard need only NumPy.

```sh
uv sync
uv run python capture.py runs/cpu.jsonl --interval 100 --samples 112 --repeats 2
uv run python analysis.py runs/cpu.jsonl --output runs/cpu-report.json
uv run python dashboard.py runs/cpu.jsonl --port 8765
uv run python -m unittest -v
```

On a CUDA host with a compatible PyTorch build and NVML:

```sh
uv run --extra cuda python capture.py runs/gpu.jsonl --device cuda --batch 2048 --interval 100 --samples 112 --repeats 2
uv run python dashboard.py runs/gpu.jsonl runs/cpu.jsonl
```

For a remote L4, `modal run modal_pilot.py --output runs/l4.jsonl` uses an
authenticated Modal CLI, a single billable function and no persistent deployment.
Create the destination directory first. The two capture modules and Modal
entrypoint are the only local source required remotely. The function returns
the readings to the local machine.

Each repeat has 11 runs in a seeded, shuffled order. `--seed` sets the initial
seed, `--threads` the PyTorch CPU thread count, and `--batch` the base batch
size. `--interval` is in milliseconds. Use a multiple of eight samples, at
least 64. At 112 readings, 100 ms and two repeats, allow just over four
minutes plus startup and warmup. Output must be a new file. For a longer study,
increase both repeat count and duration. Keep unrelated jobs off the device
where possible.

## Protocol

* The MLP and GRU predict the next token in a synthetic sequence. For each
  family and seed, reconstruct the same initial checkpoint using 16 SGD updates
  before starting each task. Full training continues to update all weights.
  Fine-tuning freezes the embedding and encoder and changes the sequence stride.
  Batch inference uses the same input shapes as training. Greedy autoregressive
  generation shifts a single context and feeds the predicted token back.
* A mixed control time-shares training and inference in half-second phases.
  A scientific control advances a periodic 2D heat equation. These are tests of
  rejection, never examples in the binary training set. Time sharing is not a
  simulation of concurrent multi-tenant execution.
* A worker executes the workload continuously, including a 250 ms warmup.
  CUDA synchronizes each step. A separate sampler records actual elapsed
  milliseconds against a monotonic clock. A full-period delay invalidates the
  attempt. The runner retries from the same seed up to twice before stopping.
  JSONL is flushed after each complete run. Use a completed, balanced file for
  evaluation; a partial capture can omit planned conditions.
* CPU readings are aggregate user, kernel and combined utilization from
  per-core tick deltas, virtual memory use and total network traffic (KiB/s).
  In the public CPU pilot, network readings were removed and the wall-clock
  timestamp reduced to a date; elapsed sample times and all classifier inputs remain.
  GPU readings use supported NVML counters: utilization, memory-controller
  activity, power in watts, SM clock in MHz and temperature in °C. Memory
  activity is a busy fraction, **not** bytes per second. On shared cloud hosts
  the runner reads the assigned device only. Sensors can have longer internal
  update periods than the requested polling interval.
* Each line contains a run ID, workload, family, seed, base batch, hardware and
  software configuration, start time, requested cadence and timestamped
  readings. No weights, input tokens, output tokens or step counts are saved.
  Capture order, timestamps, machine identity and workload metadata are not
  prediction features.

## Interpreting a report

Hold out the entire target family before fitting normalization, windows,
emissions or transitions. Train on full training plus fine-tuning versus
batch inference plus generation. Score the opposite family; reverse the fold
and pool **run counts**, not windows. Score heat against both neural families.
The paired subset restricts evaluation to full training and batch inference;
it uses the same fitted models. Different hardware studies are never pooled.
When there are at least two seeds per family, `familiar` gives an additional
reference: fit only on other seeds within that family, excluding all controls.

For each study, repeat this analysis on disjoint averages of 1, 2, 4 and 8
native readings. This models temporal integration, not independent captures.
The dashboard plots nominal timestamps and mean-centered, Hann-windowed
one-sided Fourier amplitudes with DC omitted. Inspect recorded timestamps in
the JSONL to assess jitter.

* **AR(1):** independent Gaussian channels conditioned on their previous
  observations. The first sample uses the fitted marginal. Fitting never
  constructs lag pairs between runs. Sum training minus inference log densities
  across channels and time. The `parts` in each prefix sum to its log ratio.
* **Summary / spectral:** compare diagonal Gaussian likelihoods of means and
  standard deviations, or average non-DC Fourier amplitudes in two bands, from
  non-overlapping eight-sample windows. A trailing incomplete window contributes
  no evidence. At short horizons a method may have no complete window.
* **HMM:** two Gaussian states per class, fitted by hard clustering and smoothed
  within-run transition counts. The forward filter marginalizes the hidden state.

All methods abstain below eight observations, inside ±ln(19), or when the
smaller class-average squared standardized error exceeds 4 (nearest state for
the HMM). These are heuristic safeguards. A training weight of
`1 / (1 + exp(-log_ratio))` assumes equal priors and a correctly specified
model. It is not an empirical probability of training or a guaranteed false
alarm rate. Sensor correlation, repeated readings and domain shift can produce
extreme scores even when the prediction is wrong.

`levels[].metrics[method]` contains quarter, half and full horizons in samples
(rounded down), and `first` for first crossing. `misses` counts training called
inference; add `training_abstained` for all training runs not detected. False
alarms are inference called training. Abstentions are included in the denominator
for overall correct counts. `rejected` counts controls without a binary call.
Median first-decision time is conditional on a binary decision and includes
wrong calls. `runs[].fit_ids` exposes each fold for auditing.
