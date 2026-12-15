# Analysis plan · 15 December 2026

Written after the 44-run feasibility pilot and reading the H200 dataset card,
before inspecting the new classification results. This is a local analysis plan,
not a registered study. The new experiments ask different questions.

## A. Does the choice of what to transmit matter at fixed bandwidth?

Use the public H200 recordings in the [dataset](https://huggingface.co/datasets/simgar/h200-power-workload-traces-10MHz_5s)
at revision `bcd3f8dd7873e481d0467cccfb09fb8e6ce89568`. This is an external
AC current probe, not a wattmeter. Retain the full digitizer rate inside the
meter. Compare **25 signed means/s, 25 RMS readings/s and 5 scale energies
at 5 Hz**, all float32 (100 bytes/s before framing). The primary contrast is
the last two, at five seconds. Also test 5 and 1 Hz reporting for scalar
channels and 1 and 25 Hz for five-channel packets. Compare with the published
feature tables using the same binary task and folds at each of nine rates.
Those tables use full windows; they are not sequential observations.

* Use a base-5 decomposition aligned to the source sampling rate. In each
  40 ms frame, average successive groups of five, recording the reduction
  in mean square at each of eight levels. Combine levels 1–3, 4, 5, 6 and
  7–8 into five detail energies. Retain the final signed mean separately
  to reconstruct the exact mean square. Pool energies **before** taking
  square roots or fractions. The five-channel input excludes the signed mean.
* Use mean, standard deviation, extrema, mean absolute first difference,
  lag-one correlation and normalized non-DC spectral entropy per channel.
  Additionally use relative scale energies for the multiscale input. Evaluate
  prefixes at 1, 2, 3, 4 and 5 seconds. Fit separately for each meter and look.
* Fit only on 510 genuine training and 170 inference captures. Combine the
  three Qwen sizes, and Mistral with Nemo, producing 14 lineage groups. Use
  leave-one-lineage-out predictions. Keep every transformed version of a
  capture in its assigned group. Hold out all 680 stress captures by the
  same lineage. Use one final genuine-only fit for the 250 non-AI controls.
* Use fixed extremely randomized trees (64, leaf minimum 2, balanced class
  weights, seed 731), threshold 0.5. Do not tune on held-out data. Report
  sensitivity, specificity, balanced accuracy and the worst lineage.
  Bootstrap the paired balanced-accuracy difference over 14 lineage-level
  scores, not over windows or rates. This describes dispersion with fixed
  out-of-fold scores, not model refitting uncertainty. Check the primary meter
  against shuffled labels within each model identifier.

## B. What survives conservative stopping?

For the 5 Hz scale meter only, reserve four randomly ordered lineages for
fitting (seed 731), leaving ten groups for a rotating nine-calibration,
one-test comparison. Fit independent classifiers at the five looks. For each
candidate class, reduce each calibration lineage to the largest contrary vote
over all its genuine examples of that class and all looks. Rank the running
maximum for one test recording against those nine maxima, with ties counted
against rejection. Remove a label when its rank p-value is ≤0.10. Stop at
the first singleton. If both or neither remain at the horizon, abstain.
Compare with a first 90% vote on the same fitted models. Report inconclusive
calls separately. Check the feasibility of a 5% threshold before interpreting.
These ranks require exchangeable lineage blocks; this curated sample cannot
establish that assumption. No guarantee for stress traces or new devices.

## C. Do similar results transfer between GPU architectures?

Collect 3 requested GPUs (L4, A100-40GB, H100), 3 independently randomized
seed sessions per device, 4 causal neural families, 2 base batches and 5
tasks, plus heat and FFT controls per session. Each trace lasts eight seconds.
Full training and batched inference are the matched binary reference; test
fine-tuning, generation, separate-stream mixed jobs and scientific workloads
without fitting on them. Classify runs, never individual windows.

Hold out a seed, a GPU type, a neural family, and the union of the target
GPU type and family (test their intersection). Compare absolute summaries
against within-run variation, with power, SM clock, GPU and memory activity
only. Exclude temperature, capture order and device identity. Repeat at
100, 200, 400 and 800 ms; check the effect of trimming the first two seconds.
Use the same fixed forest as A. Do not compare H200 current probe and NVML
scores as if sensor rate were their only difference.
