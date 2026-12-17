# What Lean checks: prime balance

[Manuscript](../../preprints/Counting-prime-balance-December-15-2026/paper.pdf) · [proof target](PrimeBalanceProofs.lean) · [proof checklist](PROGRESS.md)

**Partial formalization.** Use Lean 4.36.0 and the pinned Mathlib v4.36.0. On a fresh remote worker run `lake exe cache get` if necessary and then `LEAN_NUM_THREADS=1 lake build` in this directory. The default target imports the base proof and the follow-up modules. The clean build record and remaining obligations are in [PROGRESS.md](PROGRESS.md).

All names below are in `Sidep.PrimeBalance`. `member n` requires $n>0$ and exactly the equality $\omega(n)+\Omega(n)=\operatorname{sopf}(n)$, using `Nat.primeFactors` for support and `Nat.factorization` for multiplicities.

| Declaration | Statement checked |
|---|---|
| `even_criterion` | If $m$ is odd and $e>0$, then $2^e m$ is a member iff $D(m)\ge0$ and $e=D(m)+1$. |
| `exact_count` | Equation (4) at $q=2$ for every natural cutoff: a bijection for the even terms and an exact split into even and odd contributions. |
| `in_relaxed`, `in_exceptional` | The finite search sets bounded by the cutoff cubed contain exactly the odd parts satisfying the indicated inequalities. `under` uses multiplication by integer powers on opposite sides, including for negative exponents. |
| `finite_error` | Equation (5) at $q=2$: the absolute discrepancy from the relaxed count is bounded by the exceptional count for every natural cutoff. |
| `transfer` | For any real main term on natural cutoffs, **if** the relaxed count is asymptotically equivalent to it and the exceptional count is little-oh of it, the actual count is asymptotically equivalent to it. |

`#print axioms` for each of these base-two declarations in [PrimeBalance.lean](PrimeBalance.lean) reported `[propext, Classical.choice, Quot.sound]`.

## Arbitrary primes and the weighted model

| Module | Verified statements |
|---|---|
| [Arithmetic](PrimeBalance/Arithmetic.lean) | `prime_decomposition`, `prime_criterion_all`, `primeUnder_bound`, `prime_exact_sum`, `prime_exact_count`, `prime_discrepancy` and `prime_finite_error` give the signed-exponent split, finiteness and both corrections for every prime at natural cutoffs. |
| [RealCutoff](PrimeBalance/RealCutoff.lean) | `cost_eq_sum_primeExponentCost` rewrites the cost as a sum over the actual factorization. `in_relaxedAt` is the exact real sublevel test. `real_exact_count`, `real_discrepancy` and `real_finite_error` include (4) and (5) for every prime and real $X\ge1$. Only the integer solution cutoff is floored. |
| [Euler](PrimeBalance/Euler.lean) | Convergent local laws and Euler product, differentiation of the series, `existsUnique_saddle` for $y>0$, `saddle_strict_min`, `tendsto_saddle_atTop`, `moment_bounds_at_saddle` for (8), and the Lyapunov ratio. |
| [PrimeSums](PrimeBalance/PrimeSums.lean) | Ordinary prime number theorem, support and cost equivalents (7), (10), `saddle_scale`, `isEquivalent_inv_saddle_add`, `isEquivalent_inv_sq_saddle_add`. The finite Abel error bounds use the **actual** supremum bound on an interval; they do not supply the quantitative PNT remainder. |
| [Characteristic](PrimeBalance/Characteristic.lean) | Prime characteristic products, damping and central comparison, Fourier inversion, `saddle_schwartz_fourier_local_limit` and its joint version with fixed marks. The marked result retains the moving zero-frequency probability factor. |
| [IntegerLaw](PrimeBalance/IntegerLaw.lean) | `tsum_rough_exp_neg_cost` proves the normalization by the Euler product, `hasSum_integerMass` gives total mass one, `gatedCostChar_eq_tsum` and `spectralMean_gatedCostChar_eq_tsum` identify the gated Fourier quantities with sums over integers. The gate may restrict prime exponents without changing the original normalizer. |

The Schwartz test limits do not, by themselves, yield a discontinuous cutoff or compute the limiting marked-event probabilities. **Theorems 1–3 are not yet verified end to end.** In particular this checkpoint does not discharge the hypotheses of `transfer` or establish (2), (3) or the final joint law on uniformly sampled solutions. This proof project does not certify the numerical scripts.
