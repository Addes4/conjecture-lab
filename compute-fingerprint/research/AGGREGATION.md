# Exploratory extension: before or after the meter?

Planned after seeing high single-GPU scores and severe failures on some
lineages. It is a synthetic stress experiment, **not** an observation from
a data center. Predict whether one source among N is doing full training
or LoRA versus all N sources serving inference. Use N = 1, 2, 4, 8.

For each of the 17 models, take the ten recordings each of inference, full
fine-tuning and LoRA. For each focal index, randomly order the nine remaining
inference recordings of that model. Add the first N–1 as common backgrounds
to all three focal conditions. Circularly offset each background by a seeded
integer number of 40 ms frames. Average the original signed traces *before*
the meter. This retains the cross terms lost by adding measured energies,
but assumes linear superposition, equal gains, identical sample clocks,
independent workload executions and no coupling between devices. Each
individual source comes from the same H200, recorded at a different time.

Compare to the shortcut of summing scale energies and dividing by N² after
metering, with the same offsets. Fit fresh classifiers per N and method,
using the same 5 Hz scale packet, five-second feature extraction, 0.5 vote
and 14 lineage holdouts as the primary analysis. Weight the two training
variants equally within the training class. No donor crosses a split.
The ten panels per model are **dependent**: they reuse recordings. Tabulate
balanced accuracy, training sensitivity by variant, false alarms and
paired ordering (training vote above its matched inference vote; ties half).
This last metric gives an analyst the paired counterfactual, which a real
inspector would not have.
