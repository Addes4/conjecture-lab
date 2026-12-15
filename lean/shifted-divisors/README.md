# What Lean checks: shifted divisor sums

[Manuscript](../../preprints/Divisor-sums-near-the-target-December-15-2026/paper.pdf) · [Lean module](ShiftedDivisors.lean)

From this directory run `lake build` with the pinned Lean 4.36.0 and Mathlib v4.36.0. The direct imports are `Mathlib.NumberTheory.ArithmeticFunction.Misc` and `Mathlib.Tactic.NormNum.Prime`. All declarations below are in `Sidep.ShiftedDivisors`.

| Declarations | Scope |
|---|---|
| `residue_witness`, `obstruction` | For a prime $p$, a selected divisor of $mp$ not divisible by $p$ already divides $m$. This excludes target $mp-h$ when $0<h\le mp$ and $h+\sigma(m)<p$. |
| `family`, `counterexample`, `no_inclusion`, `unbounded_counterexamples` | The numbers $945p$ for all primes $p>1921$ are odd and abundant and cannot represent $945p-1$. The specific integer is 1,824,795. The OEIS inclusion fails and the counterexamples are unbounded. |
| `scale`, `sharp_gap`, `first_deficit` | Multiplication scales proper representations. The first positive deficit for $945p$ is exactly $p-1920$, including 11 at $p=1931$. |
| `semiperfect_multiple`, `semiperfect` | Every positive multiple of 945, in particular 1,824,795, is a sum of distinct proper divisors. |
| `no_negative_shift` | For $v\mid n$, if $H$ plus the sum of all divisors not divisible by $v$ is less than $v$, no selected subset has a sum congruent to $-h$ modulo $n$ for $1\le h\le H$. |
| `exact_split`, `positive_shift`, `representation_product` | Under the same separation, for $n>0$ and $0\le h\le H$, the two contributions to $n+h$ must be $n$ and $h$. The proof includes existence in both directions and a bijection proving the representation-count identity in Theorem 6. |

The module uses Mathlib's `Nat.divisors` and `Nat.properDivisors`. A representation is a finite subset; duplicates are excluded by construction. The kernel checked all fifteen printed declarations using `[propext, Classical.choice, Quot.sound]` only.

Lean does not verify the computational claim that no smaller counterexample exists, the analytic estimates for the frequency of separating moduli, the lower-bound construction for the window, or the density limits.
