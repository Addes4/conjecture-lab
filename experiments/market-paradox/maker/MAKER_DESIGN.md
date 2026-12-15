# Research note 04 · adverse selection

**Primary question.** Can a liquidity supplier use other contracts on the same fixing to recognize adverse fills beyond what their own book and public spot moves reveal? This is a retrospective research design, not an external registration. The October 15 schema and the previous quote-only studies have been inspected. Print-linked performance is not yet known.

## Design frozen before scoring

Use the 60 pinned 13:00 UTC hours, October 15–December 13, 2026. Primary universe: same-day interior ranges with two threshold contracts. October 15–November 3 supplies training, November 4–13 validation, November 14–December 13 final evaluation. Prior studies used quote and settlement data from these dates; they are not a wholly untouched market regime.

Map a taker BUY of YES or SELL of NO to sign +1. Map the reverse to −1. Convert NO prices to the YES axis. Match a date-stratified sample by transaction hash to Polymarket's taker-only API. A print may represent many makers. No individual trader attribution or promise of fills.

For a transaction at price p with taker direction s, pre-trade midpoint m and later mark m', the maker's gross markout is s(p−m') = s(p−m) − s(m'−m). The first component is spread capture and the second is adverse price movement. Use signs consistently for both sides. Score 30 seconds as primary; check 5 and 60 seconds and settlement as secondary. Fit and evaluate in cents per share; report day-weighted estimates and 7-day moving-block intervals. Use only data observed by the preceding completed second with at least one second of lead time. Never derive an input from the eventual fill, identity of a future aggressor, future midpoint, or future labels.

**Tests.** Start with actual matches, excluding stale/missing inputs. Compare a fixed fraction of likely adverse matches flagged by (a) own quotes and public spot, (b) the additional raw threshold discrepancy, (c) a filtered reference and flow features. Estimate the expected loss conditional on a fill. Assess whether cancellation can avoid adverse exposure without discarding favorable spread capture. The main economic measure is the change in average gross 30-second maker markout per original opportunity, including zero from skipped cases. Report coverage, missingness and adverse-selection cost rather than only win rates.

Then model opportunity selection explicitly on a fixed clock. Test a competing-risk survival model (qualifying trade versus quote replacement or censoring), exponential self-excitation of trade flow, a causal Kalman-style fair-value estimator and finite-horizon inventory control. Require a sensitivity test for queue position, delays, adverse fills and a same-coverage passive benchmark. Each model is a hypothesis; a negative result must be retained. Additional screens and settings chosen after results are exploratory.

**Limitations.** A trade summary is evidence of demand, not proof of where a hypothetical order sat in a queue. Level changes include fills, replenishment and cancellations. Individual cancellations, FIFO placement, failed attempts, incentives and actual latency are not identified. Label any execution model as a simulation. No orders are submitted.
