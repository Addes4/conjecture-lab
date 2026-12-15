# [Which side gets hit, and does it cost the maker?](paper.pdf)

**Family:** [002. Demand and adverse selection in prediction markets](../../CONTENTS.md#family-002)

**Date:** December 15, 2026

**Status:** Exploratory empirical working paper. Not peer reviewed. The reported marks are conditional on observed matches; fills of hypothetical orders are simulated.

A market maker can identify which quote will attract demand without knowing which orders will lose money. We ask whether signals from contracts linked to the same closing price help separate those tasks.

Across 3,034 held-out transactions the full withdrawal screen changed the gross 30-second mark by **−0.014 cents per original print** relative to the local screen (95% interval −0.038 to +0.009). Adjusting each model by its own random withdrawal benchmark gave +0.012 cents (−0.024 to +0.055). The result is inconclusive under either comparison. The stronger finding concerns demand: cross-market signals improved prediction of opposing trade activity. The observed data do not identify individual queue priority or actual profits.

## Supporting materials

- [Data, source terms and reproduction](../../experiments/market-paradox/maker/) · [Analysis design](../../experiments/market-paradox/maker/MAKER_DESIGN.md)
- [Markouts](../../experiments/market-paradox/maker/results/markouts.json) · [Competing risks](../../experiments/market-paradox/maker/results/maker_survival.json) · [Queue sensitivity](../../experiments/market-paradox/maker/results/selection.json) · [Control outcomes](../../experiments/market-paradox/maker/results/control.json)
- [Independent calculator](../../experiments/market-paradox/maker/audit.py) · [Counterexample tests](../../experiments/market-paradox/maker/test_maker.py)

## Provenance and verification

The human requester proposed the research scope, encouraged independent checks and specified publication conventions. An AI coding agent designed and implemented the analysis, assembled the derived data, wrote the manuscript and ran the checks. A separate AI reviewer independently computed the primary contrast and selected secondary quantities from the released panels and scores without importing the main audit. The lead agent checked those results and corrected the distinction between direct and random-adjusted comparisons. No claim of independent human replication or formal verification is made.

This study extends the earlier [transaction work](https://github.com/Addes4/sidep/tree/0dcf321/market-paradox/research). It reuses the market parser, selected hours and underlying spot inputs; earlier results informed hypothesis choice. The new survival, directional, queue and control analyses are not independent replications of the earlier price studies. Displayed queues are incomplete, clocks are sampled at one second, and only 30 dates contribute to the main test. The directional and thinning diagnostics were exploratory.

Run from the repository root:

```sh
cd experiments/market-paradox/maker
python3 -B audit.py
uv run --no-project --python 3.13 --with scipy==1.16.3 --with numpy==2.5.5 python -B -m unittest -q
```

The offline audit checks 60 payloads, 787 reported taker-direction comparisons and the gross markout and policy totals. Expected: 3,034 test prints, 775 qualifying touches among 133,015 evaluable sides and conditional side accuracy of 70.51% versus 76.86%. The 14 tests exercise timing, sign, missing depth, fractional queue units, censoring, feature leakage, the inventory cap and the Bellman update. See the [experiment guide](../../experiments/market-paradox/maker/README.md) for tested methods, failed checks, upstream reconstruction and limitations. The editor rebuilt the paper, reran the model fits and simulations from the frozen panels, and separately recomputed both withdrawal contrasts and their intervals from the transaction table. External matching has not been independently re-downloaded for the audit.

## Build

From `build/` with TeX Live 2026, including NewTX, TikZ, microtype and hyperref:

```sh
pdflatex -no-shell-escape -halt-on-error -output-directory=.. paper.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=.. paper.tex
```

## Citation

```bibtex
@misc{marketParadox2026pressure,
  title = {Which side gets hit, and does it cost the maker? Cross-market signals, adverse selection and the cost of withdrawing a quote},
  year = {2026},
  howpublished = {Market Paradox research preprint},
  url = {https://github.com/Addes4/sidep/blob/main/preprints/Which-side-gets-hit-December-15-2026/paper.pdf}
}
```
