# What Lean checks: shifted divisor sums

[Published manuscript](../../preprints/Divisor-sums-near-the-target-December-15-2026/paper.pdf) · [entry point](DivisorProofs.lean)

Use a clean checkout with the pinned Lean 4.36.0 and Mathlib v4.36.0. From this directory fetch compiled dependencies with `lake exe cache get` if needed, then run `LEAN_NUM_THREADS=1 lake build`. All declarations below are in `Sidep.ShiftedDivisors`.

| Declarations | Scope |
|---|---|
| `residue_witness`, `obstruction` | For a prime $p$, a selected divisor of $mp$ not divisible by $p$ already divides $m$. This excludes target $mp-h$ when $0<h\le mp$ and $h+\sigma(m)<p$. |
| `family`, `counterexample`, `no_inclusion`, `unbounded_counterexamples` | The numbers $945p$ for all primes $p>1921$ are odd and abundant and cannot represent $945p-1$. The specific integer is 1,824,795. The OEIS inclusion fails and the counterexamples are unbounded. |
| `scale`, `sharp_gap`, `first_deficit` | Multiplication scales proper representations. The first positive deficit for $945p$ is exactly $p-1920$, including 11 at $p=1931$. |
| `semiperfect_multiple`, `semiperfect` | Every positive multiple of 945, in particular 1,824,795, is a sum of distinct proper divisors. |
| `no_negative_shift` | For $v\mid n$, if $H$ plus the sum of all divisors not divisible by $v$ is less than $v$, no selected subset has a sum congruent to $-h$ modulo $n$ for $1\le h\le H$. |
| `exact_split`, `positive_shift`, `representation_product` | Under the same separation, for $n>0$ and $0\le h\le H$, the two contributions to $n+h$ must be $n$ and $h$. The proof includes existence in both directions and a bijection proving the representation-count identity in Theorem 6. |

The [original module](ShiftedDivisors.lean) uses Mathlib's `Nat.divisors` and `Nat.properDivisors`. A representation is a finite subset; duplicates are excluded by construction.

## Follow-up statements

| Module and declarations | Scope |
|---|---|
| [Minimum](ShiftedDivisors/Minimum.lean): `minimum`, `least_counterexample` | Every smaller odd abundant positive integer represents its predecessor. The published example is the least exception. |
| [Split](ShiftedDivisors/Split.lean): `outsideSum_coprime`, `simultaneous_shifts_coprime`, `positive_shift_counterexample`, `Split.window_counts`, `Split.lower_counts` | Exact nonmultiple sum; all shifts on each side; counting reductions including the half-window for sharpness. |
| [Dense](ShiftedDivisors/Dense.lean): `tDense_iff_primePrefix`, `existsUnique_densePrefix`, `largeDenseDivisors_card_le`, `noSeparatingSplitUpTo_card_le` | Lemmas 3 and 4. Equivalence with the ordered prime-power definition, uniform prefix bound and dyadic-triple removal, with explicit constants. |
| [Upper](ShiftedDivisors/Upper.lean): `window_upper`, `simultaneous_exception_set`, `productFailure_upper`, `fixed_shift_density` | Theorem 2 upper inequalities and Theorem 6 simultaneous upper bound for real $1\le H\le X$. Corollary 7 gives a positive limiting density at every fixed nonnegative integer shift with the stated lower bounds. |
| [Coverage](ShiftedDivisors/Coverage.lean): `representable945_iff`, `CentralCoverage.mul_prime_pow`, `dense945_representations`, `dense945_coveredProducts_mul` | The seed misses only 2 and 1918 within its full sum interval. Prime-power propagation gives the odd abundant first factors and both representations. |
| [Mertens](ShiftedDivisors/Mertens.lean): `Mertens.A_bounds`, `Mertens.V_bounds`, `Mertens.mass_split`, `Mertens.moment_split` | Two-sided estimates for finite sums and products over primes, and local conservation identities. |
| [DenseLower](ShiftedDivisors/DenseLower.lean): `DenseLower.crossingMass_bounds`, `DenseLower.weighted_window`, `DenseLower.denseRoughUpTo_card_lower` | Global stopping estimates, a positive weighted slice of 11-dense integers with prime factors above 7 and a pointwise lower count. |
| [RoughLower](ShiftedDivisors/RoughLower.lean): `roughUpTo_card_lower_rpow`, `roughUpTo_sigma_tail_cube`, `goodRoughProducts_card_lower` | Lower count of rough integers, averaging away large divisor sums, and distinct surviving products under explicit slice conditions. |
| [Lower](ShiftedDivisors/Lower.lean): `dense945Products_count_lower`, `window_bounds`, `positive_shift_bounds` | Lemma 5 and the complete uniform Theorem 2 inequality chain for real $X\ge1890$, $1\le H\le X$. Theorem 6 sharpness holds already for odd abundant integers with some positive proper representation count at $n+h$ but no representation of $h$, for $X\ge1890$ and $2\le H\le X$. Both comparison constants are independent of $X,H$. |

The proof uses finite telescoping and Chebyshev estimates to supply the inequalities needed in place of stronger quoted asymptotics. It does not assert a formalization of every stronger theorem in the cited literature.

## Minimum certificate

`Minimum.rough_bound` uniformly bounds the divisor sum after adjoining factors whose least prime is at least the current candidate. `Minimum.Tree.sound` validates an arbitrary tree of pruning bounds, proper factors for composite skips, and the two branches after taking a factor. The test permits repeated primes. At abundant leaves the encoded proper divisors to omit must be strictly decreasing, divide the number, and sum to $\sigma(n)-2n+1$. Their complement sums to $n-1$. `Minimum.root_checked` checks the [specific tree](ShiftedDivisors/Minimum/Certificate.lean) using `decide +kernel`.

The optional command `python3 -B ShiftedDivisors/Minimum/generate.py` compares regenerated hints byte for byte. Neither the generator nor an external census is part of the proof. The `IsLeast` result does not verify the paper's separate descriptive census totals or computational Table 1.

The thirteen principal `#print axioms` reports in `DivisorProofs.lean` use only `[propext, Classical.choice, Quot.sound]`.

## Reproduction record

Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The project was checked from clean sources on Linux and macOS with pinned dependencies. The build reported 176 axiom checks including repeats.

Source digest `2588e373e6010da65eca06c03a9e75e6c2faba7edd66fd4ee7178467ef6a5da5`. Include all tracked Lean files in this project, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. Sort by project-relative path as UTF-8 text. For each file feed the path, a zero byte and the raw SHA-256 of its contents to one SHA-256 computation.
