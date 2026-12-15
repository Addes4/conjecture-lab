# Independent recording campaign and compression follow-up

Exploratory extension written after seeing the original single-GPU and
superposition results. No target classification outcomes have yet been read.
Use the 300 five-second replication traces only from Tom Kimpson's public
[release](https://doi.org/10.5281/zenodo.23521636), not the separate episode
or long-idle data. This tests a new acquisition campaign, not an independently
sampled fleet of accelerators. It may involve similar or shared hardware.

1. Try block-adaptive, 5-bit logarithmic sampling of 25 five-scale measurements
   per second. Include per-channel min/max in the actual packet. Compare with
   5 Hz float32 measurements. Count bytes and look latency, including the cost
   of waiting for the end of a one-second packet. Use the measured traces for
   each experiment. Do not tune the codec on test labels.
2. Resample the second corpus to 156,250 samples/s, antialiasing before rate
   conversion, and align averaging scales from 12.8 µs up to 40 ms. Compare
   within-campaign subject holdout vs fitting only on the original corpus.
   For transfer, use two gain-independent feature sets: scale fractions and
   relative dynamics on the four lower scales. The fast band is not comparable.
   No test-target examples enter the transferred classifier.
3. For each of five subjects, divide 20 replicates into separate banks of ten.
   In each bank construct the same one-of-N panels, N=1,2,4,8. All donors
   remain in the same subject and bank. Sum waveforms before or after the
   nonlinear front end and compare the two scores. In each fold, hold out
   an entire subject. Repeat at 100 bytes/s using the codec.
4. A declaration experiment: allow a detector access to ten inference-only
   reference panels of the same subject and size, from the opposite bank.
   Standardize summary features by subtracting the reference median, with
   no test-bank donors used as references. Apply the identical construction
   inside the fitting subjects. Compare full-feature classifiers without
   enrollment. The two banks swap roles; neither creates a new subject.
   No claims of anytime false-alarm control or independent trials.
