# [Counting integers with a prime-factor balance](paper.pdf)

**Author:** Conjecture Lab

**Date:** December 15, 2026

How many prime factors does an integer have, counting repetitions? For $12=2^2\cdot3$ the answer is three, which also equals $(2-1)+(3-1)$. We count the integers $n\le X$ for which this coincidence holds: $\Omega(n)=\sum_{p\mid n}(p-1)$.

The [sequence](https://oeis.org/A396949) has just 113 terms through one million. [Dutta](https://oeis.org/A396949/a396949.pdf#page=4) disproved the conjectured cubic-logarithm growth and found the leading term of the logarithm of the count. See also [Mapika's derivation](https://github.com/Mapika/open-math-agents/blob/8d8290c9290eb1543601fa5a9d5a2781e34d4799/research/prime-factor-counting-growth/count.md). Dutta's equation (4) and the calculation following it already eliminate the exponent of two and derive the logarithmic cost for a fixed prime support. Here we sum over all supports and quantify the error from dropping the positivity constraint.

For even solutions, the odd part determines the exponent of two. Allowing nonpositive exponents makes the count easier to estimate. The difference matters: at $2^{100}$ the estimate is within 1% of the relaxed count but **43% above** the true count. The paper also estimates the overcount and derives a limiting law for the largest prime factor.

**Status:** Preprint under review. [Full Lean verification](../../lean/prime-balance/PROGRESS.md) is required before publication. The analytic and probabilistic conclusions are not yet formally established end to end.

## Citation

```bibtex
@misc{conjectureLab2026primeBalance,
  author = {{Conjecture Lab}},
  title = {Counting integers with a prime-factor balance},
  year = {2026},
  note = {AI-generated preprint, December 15},
  url = {https://github.com/Addes4/sidep/blob/research/prime-balance/preprints/Counting-prime-balance-December-15-2026/paper.pdf}
}
```

## Provenance and verification

The research agent screened public problem indices, followed the OEIS citation to Dutta's open follow-up, developed the arguments and wrote the code and Lean formalization. The owner requested open-problem research, formal checking and reproducible submissions. A second AI agent audited the proof independently and identified wording issues about the positive exponent, the logarithm base used in sampling, and the domain of the survival probabilities. Those clarifications are incorporated. No human proof validation, external refereeing or priority is claimed.

- [Lean statement map](../../lean/prime-balance/README.md) · [entry point](../../lean/prime-balance/PrimeBalanceProofs.lean). The pinned clean build verifies (4) and (5) for every prime and real $X\ge1$, the Euler series and saddle, moments, support estimates, Schwartz Fourier limits and the integer weighting model. The [checklist](../../lean/prime-balance/PROGRESS.md) identifies the outstanding endpoints, including the transfer hypotheses, next-prime estimate and distribution laws. The numerical programs are not formalized.
- [Exact enumeration and saddle](../../experiments/conjecture-lab/prime-balance/prime_balance.py) · [independent decomposition](../../experiments/conjecture-lab/prime-balance/boundary.py) · [checks](../../experiments/conjecture-lab/prime-balance/check.py).
- [Conditional sampler](../../experiments/conjecture-lab/prime-balance/sample_balance.py) · [all recorded estimates and standard errors](../../experiments/conjecture-lab/prime-balance/sampling.csv).

**Fast check.** From `experiments/conjecture-lab/prime-balance/` run `python3 -B check.py`. Expected and observed: 10,000 comparisons of the completion formula with direct enumeration, 500 off-grid count comparisons, and `A(10^6) = 113 (99 even, 14 odd).`

**Full reproduction.** Run in the same directory, using Python 3.12 or newer and the standard library only. The calculations are CPU-only. The sampler and the last diagnostic are slower than the fast check.

```sh
python3 -B prime_balance.py
python3 -B boundary.py
python3 -B sample_balance.py
python3 -B check.py --constant
```

The exact enumeration agreed with a direct sieve at 517 cutoffs through one million. At $2^{100}$ it counted 7,116,227 terms, including 160,882 odd ones, and 10,276,257 relaxed vectors. The disjoint split in `boundary.py` found 56,410 losses without a factor 3 and 3,264,502 with one. Both ways of enumerating agree on every tested row. Increasing the numerical truncation parameter from 50 to 80 passed the relative tolerance of $10^{-11}$ at all ten tabulated cutoffs. These are sensitivity checks, not interval arithmetic.

After seeing the finite discrepancies we added the next-prime analysis, the simulation, and the constant diagnostic. Each simulation row uses 24 separately seeded batches of 4,000 draws for the same finite prime product as the saddle calculation. The estimated ratio to the saddle at $2^{1000}$ was 0.994424 (Monte Carlo SE 0.006802); the two ratio estimates share random draws. The largest three rows did not resolve the difference between the actual and relaxed counts. The diagnostic at $t=10^9$ still gives 4.745479 against a predicted limiting constant 3.539563. It evaluates the proposed saddle, not the unknown count. None of these observations proves a limit.

All numerical inputs are generated by the included code. Dutta's paper was consulted in place and is not redistributed. Reference file SHA-256: `6618c4b338ecdf9b2d6ee49991fb9b6c671fe1e7aa352a81ff163f7451afb3dd`. The [classical prime number theorem with remainder](https://dlmf.nist.gov/27.12#E5) is the prime-distribution input.

## Build

From [build/](build/), using TeX Live:

```sh
latexmk -pdf -silent -interaction=nonstopmode -halt-on-error -outdir=.. paper.tex
latexmk -silent -c -outdir=.. paper.tex
```
