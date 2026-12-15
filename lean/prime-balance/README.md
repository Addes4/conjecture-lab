# What Lean checks: prime balance

[Manuscript](../../preprints/Counting-prime-balance-December-15-2026/paper.pdf) · [Lean module](PrimeBalance.lean)

Use Lean 4.36.0 and the pinned Mathlib v4.36.0. From this directory run `lake build`. On a fresh checkout `lake exe cache get Mathlib.Data.Nat.Factorization.Basic Mathlib.Analysis.Asymptotics.AsymptoticEquivalent` can fetch compiled dependencies first. The tested build succeeded.

All names below are in `Sidep.PrimeBalance`. `member n` requires $n>0$ and exactly the equality $\omega(n)+\Omega(n)=\operatorname{sopf}(n)$, using `Nat.primeFactors` for support and `Nat.factorization` for multiplicities.

| Declaration | Statement checked |
|---|---|
| `even_criterion` | If $m$ is odd and $e>0$, then $2^e m$ is a member iff $D(m)\ge0$ and $e=D(m)+1$. |
| `exact_count` | Equation (4) at $q=2$ for every natural cutoff: a bijection for the even terms and an exact split into even and odd contributions. |
| `in_relaxed`, `in_exceptional` | The finite search sets bounded by the cutoff cubed contain exactly the odd parts satisfying the indicated inequalities. `under` uses multiplication by integer powers on opposite sides, including for negative exponents. |
| `finite_error` | Equation (5) at $q=2$: the absolute discrepancy from the relaxed count is bounded by the exceptional count for every natural cutoff. |
| `transfer` | For any real main term on natural cutoffs, **if** the relaxed count is asymptotically equivalent to it and the exceptional count is little-oh of it, the actual count is asymptotically equivalent to it. |

`#print axioms` for each of these declarations reported `[propext, Classical.choice, Quot.sound]`. The proofs use no added axioms or proof placeholders.

The hypotheses of `transfer` are **not** discharged by this development. The analytic estimates, the probability limit statements, extensions to other fixed primes, and the Python code are not verified by Lean.
