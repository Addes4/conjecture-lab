# Can related contracts predict costly fills?

[Manuscript](../../../preprints/Which-side-gets-hit-December-15-2026/paper.pdf) · [Study design](MAKER_DESIGN.md) · [Transaction results](results/markouts.json) · [Quote risks](results/maker_survival.json) · [Queue stress](results/selection.json) · [Control](results/control.json)

When someone buys at a maker's ask, the maker earns the difference between the sale price and the earlier midpoint but loses if the midpoint rises. We found stronger evidence for identifying **which side will attract demand** than for choosing **which trades to refuse**. One cannot infer a passive trading return from either measurement.

## Fast independent check

From the repository root:

```sh
cd experiments/market-paradox/maker
python3 -B audit.py
```

Python 3.11+; standard library only, local data, no keys. The checker reads the frozen records and predictions without importing any model. It checks 60 day payloads, 787 reported sign comparisons, markouts and selection benchmarks, risk scores, the two conditional side comparisons, queue-volume thresholds and policy totals. It does not re-fetch exchange data, validate an order's true priority or independently certify model fitting.

Expected headline output (rounded):

```text
3,034 test prints; capture 1.1340c; 30s gross 0.5293c; direct -0.0138c; random-adjusted +0.0120c.
standard: 775 of 133,015 events; flow+queue 0.031198, full+queue 0.030206; one-side accuracy 70.51% -> 76.86%.
strict: 400 of 133,015 events; flow+queue 0.017807, full+queue 0.017461; one-side accuracy 67.81% -> 72.99%.
```

The 133,015 denominator counts evaluable **quote sides**. The side accuracy comparisons instead condition on 742 and 382 **pairs** respectively. “Strict” gives priority to a quote change in a same-second race. This includes 374 observed changes and one coincident loss of coverage counted as replacement. Initial transaction screens, clock risks and control simulations answer different questions and must not share denominators.

## Refit from the release data

Use a fresh copy: these commands rewrite the derived results. The fitted environment used CPython 3.13, NumPy 2.5.5 and SciPy 1.16.3. `uv` supplies an isolated environment; subsequent runs can use `--offline` once cached. No GPU is required. Allow a few GB of RAM; optimizer, BLAS and platform differences may alter low-order digits. Run in the directory above.

```sh
uv run --no-project --python 3.13 --with scipy==1.16.3 --with numpy==2.5.5 python -m unittest -q
uv run --no-project --python 3.13 --with scipy==1.16.3 --with numpy==2.5.5 python markouts.py
python3 maker_checks.py
uv run --no-project --python 3.13 --with scipy==1.16.3 --with numpy==2.5.5 python maker_survival.py
python3 selection.py
python3 control.py
python3 -B audit.py
```

The survival step also produces the local `results/maker_predictions.json.gz` input for the policy model. It is omitted from the submission because it is reproducible and the fast audit does not require it. `results/clock_scores.json.gz` contains the saved probabilities needed for independent scoring. Intervals are conditional on the fitted model; all tables are exploratory estimates, not repeated draws of the trading process.

## What is stored

- [Daily inputs](results/maker/) are compressed JSON arrays. [Coverage](results/maker_coverage.csv) records SHA-256 of each **decompressed** JSON payload. Each entry is one range market and day, with asset, market identifier, range endpoints in cents, binary outcome and three arrays. `messages` contains receipt milliseconds and YES-equivalent taker sign for the match history. `prints` holds venue milliseconds, nonnegative receipt lag, taker sign, price in ten-thousandths of a dollar, microshares, the two decision vectors and later midpoint observations. The future midpoint is stored as the sum of bid and ask ticks; divide by 20,000 for dollars.
- `clock` contains decision second, signal, later mark and the bid/ask race records. A signal contains bid and ask ticks, quote age in milliseconds, threshold-implied probability, threshold spread in ticks, proxy age, filtered estimate and standard deviation, and two signed local spot effects. Queue size `ahead` is in **shares**; qualifying prints inside each race use **microshares**. Missing sizes are not zero. The events file has no wallet addresses or account identifiers.
- [Taker validation](results/maker_sides.csv) retains comparison errors, not raw API pages. [Test predictions](results/markouts_1.csv) and [longer lead](results/markouts_5.csv) are at the individual match-summary level. [Daily weights](results/maker_daily.csv), [touches](results/maker_touches.csv) and [controller paths](results/control_daily.csv) support the checks. A 30-second mark uses the print clock for the first study and the decision clock for the policy stress.
- [Model implementation](maker_models.py), [competing risks](maker_survival.py), [markouts](markouts.py), [control](control.py), [tests](test_maker.py). No model places an order.

## Rebuild the source panel (optional)

This submission is self-contained for the offline checks and model refit. It adapts the same contract parser and the 60 source hours previously used in [Market Paradox](https://github.com/Addes4/sidep/tree/0dcf321/market-paradox/research). It includes the earlier [transaction-screen study](https://github.com/Addes4/sidep/blob/0dcf321/market-paradox/research/MAKER_DESIGN.md) and extends it with fixed-clock competing risks, a directional control and explicit queue and inventory simulations. Do not count the original 3,034 transactions as a new replication. No checkout, exporter or catalogue from that branch is needed.

Run the following from `experiments/market-paradox/maker/` in a disposable copy with internet access. The two archive passes transfer roughly 11 GB in total and use temporary Parquet files. The endpoints and their retention policies can change. The [480 event hashes](results/events.csv) describe the normalized Gamma responses at acquisition; the [322 source hashes](results/impulse_sources.csv) cover 82 archive Parquet files and 240 Binance daily ZIP files. The trade extraction checks the pinned Parquet hashes. Check the event metadata and spot/quote archive versions before comparing a new run to the release. No server availability guarantee is implied.

```sh
python3 catalog.py --first 2026-10-15 --last 2026-12-13
python3 impulse_data.py --source spot
uv run --no-project --python 3.13 --with duckdb==2.0.1 python impulse_data.py --source books
uv run --no-project --python 3.13 --with duckdb==2.0.1 python maker_extract.py
python3 maker_sides.py
python3 maker_panel.py
```

`maker_sides.py` uses the busiest available market per asset and contract format on three dates, with at most six API pages per query. Match coverage may change. `maker_panel.py` freezes feature and label arrays, excluding incomplete rows as reported in the coverage table. Raw book, transaction and spot files are not committed. The recorded study used intermediate data cached during the earlier work, not a second entirely independent download from this directory.

## Limitations, corrections and provenance

The fee-free markout calculation is gross of funding, withdrawal costs and rebates. There is no participant identity, actual queue depth ahead of an individual order, proof of acceptance, priority, or cancellation acknowledgement. The policy ignores partial fills and exchange-specific order eligibility. Its inventory cap applies per market, not to a joint collateral account. The 30-second rewards can overlap; reported terminal cash flow is computed separately using the actual reported outcome. Temper the results with the small number of independent dates and post-hoc controls.

Development checks exposed a Parquet decimal overflow on one source day and a print outside the hour on another. The wider decimal conversion and time exclusion allowed all 60 days to be included. A first queue implementation mixed microshares and shares; it was discarded and a unit test and independent integer-volume audit now enforce the conversion. A flow test incorrectly expected zero for `log(1 + intensity / baseline)` with no history; it now checks `log(2)`. These are implementation corrections, not additional hypothesis tests.

**Data credits.** [Pendulum Flow v3.1](https://archive.pendulumflow.com/formats/v3.1) supplied the event archive. The selected, normalized and joined archive-derived inputs are shared for noncommercial research with attribution under [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/). [Polymarket](https://docs.polymarket.com/market-data/market-details) supplied event and outcome metadata and [trade records](https://data-api.polymarket.com/v2/openapi.json). [Binance public data](https://github.com/binance/binance-public-data) supplied spot inputs. Provider terms apply; no endorsement is implied.
