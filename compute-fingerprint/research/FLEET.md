# Prospective final check: simultaneous GPU counters

The digital superpositions and the reference tests motivate a new measurement,
not a re-interpretation of the current probe. Ask: when a group normally
serves one kind of inference, does **spatial dispersion** reveal that a member
has changed its work? Does that just detect heterogeneity?

Request one four-GPU L4 allocation and one four-GPU H100-class allocation.
Record actual SKU. Within each allocation use a separate worker per GPU;
run three seeds × four families × two batches × four randomized conditions:
all batch inference, one full training job with three batch inference jobs,
four independent training jobs, or one inference job at the other batch size
with three normal ones. Rotate the exceptional card. The last condition is a
negative control. These are independent tasks without distributed collectives.
Use a one-second settling period and five seconds of observations per run.
The sampler polls every 100 ms. No individual card traces leave the sampler.

Compare two four-field aggregate payloads. Both contain summed NVML watts, mean
GPU activity and mean memory activity. The fourth field is either mean SM
clock or the population standard deviation of GPU activity across the four
devices. Measure the time across all card queries. This is the sum of concurrent
board-level readings, **not** an analog meter. Keep a record of sampling skew.

Fit only on all-inference and one-training conditions. Evaluate on a new seed,
new neural family, new allocation and joint allocation/family holdouts. Use the
fixed forest and summaries from the first plan. Evaluate enrollment using the
other two seeds, except for seed holdout where that would leak. Count training
calls on the two controls. As an exploratory additional comparison, fit with
the alternative-batch negatives included, keeping every split intact.
An allocation is confounded with its device type. Eight accelerators across two
machines are not a representative sample of deployments.
