module

public import ShiftedDivisors.Dense
public import ShiftedDivisors.Split

/-!
# The covered first factor in Section 5

The divisor sums of 945 fill a central interval. On adding a whole layer
`p^j * Div(u)`, the translates of the old interval have gaps of at most
`2 * p^j` between their starting points. The prime growth test makes the
old interval long enough to bridge those gaps, including for repeated powers.
-/

@[expose] public section

namespace Sidep.ShiftedDivisors

open Finset

local notation "σ[" n "]" => (∑ d ∈ Nat.divisors (n : ℕ), d)

/-- The interval required in `Split.CoveredPair.coverage`. -/
def CentralCoverage (u : ℕ) : Prop :=
  ∀ s : ℕ, 3 ≤ s → s ≤ σ[u] - 3 → representable u s

/-! ## The seed -/

private def centralSet (pool : Finset ℕ) : Prop :=
  ∀ s : ℕ, 3 ≤ s → s ≤ (∑ d ∈ pool, d) - 3 →
    ∃ chosen : Finset ℕ, chosen ⊆ pool ∧ ∑ d ∈ chosen, d = s

private theorem central_insert {pool : Finset ℕ} {d : ℕ} (fresh : d ∉ pool)
    (fits : d ≤ (∑ x ∈ pool, x) - 5) (old : centralSet pool) :
    centralSet (insert d pool) := by
  intro s lower upper
  rw [sum_insert fresh] at upper
  by_cases small : s ≤ (∑ x ∈ pool, x) - 3
  · obtain ⟨chosen, sub, total⟩ := old s lower small
    exact ⟨chosen, sub.trans (subset_insert _ _), total⟩
  · obtain ⟨chosen, sub, total⟩ := old (s - d) (by omega) (by omega)
    have absent : d ∉ chosen := fun h => fresh (sub h)
    exact ⟨insert d chosen, insert_subset_insert _ sub, by rw [sum_insert absent, total]; omega⟩

private theorem first_four : centralSet {1, 3, 5, 7} := by
  have small : ∀ s ∈ Icc 3 13, ∃ chosen ∈ ({1, 3, 5, 7} : Finset ℕ).powerset,
      (∑ d ∈ chosen, d) = s := by decide +kernel
  intro s lower upper
  rw [show (∑ d ∈ ({1, 3, 5, 7} : Finset ℕ), d) = 16 by decide +kernel] at upper
  obtain ⟨chosen, member, total⟩ := small s (mem_Icc.mpr ⟨lower, upper⟩)
  exact ⟨chosen, mem_powerset.mp member, total⟩

/-- Starting from `[3,13]`, each new divisor extends the interval without a gap. -/
theorem coverage945 : CentralCoverage 945 := by
  change centralSet (945 : ℕ).divisors
  rw [show (945 : ℕ).divisors =
    {945, 315, 189, 135, 105, 63, 45, 35, 27, 21, 15, 9, 1, 3, 5, 7} by decide +kernel]
  iterate 12
    refine central_insert (by decide +kernel) (by decide +kernel) ?_
  exact first_four

/-! ## How close are consecutive attainable sums? -/

variable {u p m : ℕ}

private theorem CentralCoverage.with_edges (coverage : CentralCoverage u) (nonzero : u ≠ 0)
    {s : ℕ} (fits : s ≤ σ[u]) (low : s ≠ 2) (high : s + 2 ≠ σ[u]) :
    representable u s := by
  have one : 1 ∈ u.divisors := Nat.one_mem_divisors.mpr nonzero
  by_cases zero : s = 0
  · exact ⟨∅, empty_subset _, by simp [zero]⟩
  by_cases single : s = 1
  · exact ⟨{1}, singleton_subset_iff.mpr one, by simp [single]⟩
  by_cases last : s = σ[u]
  · exact ⟨u.divisors, Subset.rfl, last.symm⟩
  by_cases previous : s + 1 = σ[u]
  · have split := add_sum_erase u.divisors (fun d => d) one
    exact ⟨u.divisors.erase 1, erase_subset _ _, by omega⟩
  exact coverage s (by omega) (by omega)

/-- In the odd case the two possible holes are actual holes, by complementation. -/
theorem CentralCoverage.iff_of_odd (coverage : CentralCoverage u) (odd : Odd u) (s : ℕ) :
    representable u s ↔ s ≤ σ[u] ∧ s ≠ 2 ∧ s + 2 ≠ σ[u] := by
  constructor
  · intro hit
    have low : s ≠ 2 := fun eq => odd_misses_two odd (eq ▸ hit)
    obtain ⟨chosen, sub, total⟩ := hit
    have split := sum_sdiff (f := fun d => d) sub
    refine ⟨by omega, low, ?_⟩
    intro high
    exact odd_misses_two odd ⟨u.divisors \ chosen, sdiff_subset, by omega⟩
  · rintro ⟨fits, low, high⟩
    exact coverage.with_edges (fun h => Nat.not_odd_zero (h ▸ odd)) fits low high

/-- This includes `0, 1, 1919, 1920` as well as every integer from `3` to `1917`. -/
theorem representable945_iff (s : ℕ) :
    representable 945 s ↔ s ≤ 1920 ∧ s ≠ 2 ∧ s ≠ 1918 := by
  rw [coverage945.iff_of_odd (by decide), sigma945]
  omega

private theorem CentralCoverage.near (coverage : CentralCoverage u) (nonzero : u ≠ 0)
    (large : 6 ≤ σ[u]) {q : ℕ} (fits : q ≤ σ[u]) :
    ∃ b : ℕ, b ≤ q ∧ q ≤ b + 1 ∧ representable u b := by
  by_cases hole : q = 2 ∨ q + 2 = σ[u]
  · exact ⟨q - 1, by omega, by omega, coverage.with_edges nonzero (by omega) (by omega) (by omega)⟩
  · exact ⟨q, le_rfl, Nat.le_succ _, coverage.with_edges nonzero fits (by omega) (by omega)⟩

/-- Select a translate whose left endpoint is at most `s`. If the quotient
is a hole, moving back one translate still leaves `s` inside the interval. -/
private theorem translate {width scale s : ℕ} (coverage : CentralCoverage u)
    (nonzero : u ≠ 0) (large : 6 ≤ σ[u]) (positive : 0 < scale)
    (room : 2 * scale + 5 ≤ width) (lower : 3 ≤ s) (upper : s ≤ width + σ[u] * scale - 3) :
    ∃ x b : ℕ, 3 ≤ x ∧ x ≤ width - 3 ∧ representable u b ∧ x + b * scale = s := by
  let q := (s - 3) / scale
  have below : q * scale ≤ s - 3 := Nat.div_mul_le_self _ _
  rcases le_total σ[u] q with last | inside
  · have fits := (Nat.mul_le_mul_right scale last).trans below
    exact ⟨s - σ[u] * scale, σ[u], by omega, by omega, ⟨_, Subset.rfl, rfl⟩, by omega⟩
  · obtain ⟨b, le, close, hit⟩ := coverage.near nonzero large inside
    have fits := (Nat.mul_le_mul_right scale le).trans below
    have next : s - 3 < (q + 1) * scale :=
      (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self q)
    have bound := next.trans_le (Nat.mul_le_mul_right scale (show q + 1 ≤ b + 2 by omega))
    rw [Nat.add_mul] at bound
    exact ⟨s - b * scale, b, by omega, by omega, hit, by omega⟩

/-! ## Adding successive prime-power layers -/

private theorem layer_sum (prime : p.Prime) (fresh : ¬p ∣ u) (j : ℕ) :
    σ[u * p ^ (j + 1)] = σ[u * p ^ j] + σ[u] * p ^ (j + 1) := by
  rw [(prime.coprime_pow_of_not_dvd (m := j + 1) fresh).sum_divisors_mul,
    (prime.coprime_pow_of_not_dvd (m := j) fresh).sum_divisors_mul,
    Nat.sum_divisors_prime_pow (k := j + 1) prime, Nat.sum_divisors_prime_pow (k := j) prime,
    sum_range_succ, Nat.mul_add]

private theorem layer_room (prime : p.Prime) (fits : 2 * p ≤ σ[u] - 5) (j : ℕ) :
    2 * p ^ (j + 1) + 5 ≤ σ[u * p ^ j] := by
  have two := prime.two_le
  have scaled := Nat.mul_le_mul_right (p ^ j) (show 2 * p + 5 ≤ σ[u] by omega)
  rw [Nat.add_mul, Nat.mul_assoc, ← pow_succ'] at scaled
  have positive : 0 < p ^ j := pow_pos prime.pos j
  have split := sum_multiples_add_outsideSum u (p ^ j)
  omega

private theorem add_layer {j x b : ℕ} (prime : p.Prime) (fresh : ¬p ∣ u)
    (old : representable (u * p ^ j) x) (extra : representable u b) :
    representable (u * p ^ (j + 1)) (x + b * p ^ (j + 1)) := by
  obtain ⟨left, leftSub, leftSum⟩ := old
  obtain ⟨right, rightSub, rightSum⟩ := extra
  have positive : 0 < p ^ (j + 1) := pow_pos prime.pos _
  have nonzero : u ≠ 0 := fun h => fresh (h ▸ dvd_zero p)
  have oldSub : left ⊆ (u * p ^ (j + 1)).divisors := by
    refine leftSub.trans (Nat.divisors_subset_of_dvd (Nat.mul_ne_zero nonzero positive.ne') ?_)
    rw [pow_succ, ← Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have newSub : right.image (fun d => d * p ^ (j + 1)) ⊆ (u * p ^ (j + 1)).divisors := by
    intro d member
    obtain ⟨k, belongs, rfl⟩ := mem_image.mp member
    exact (mem_scaled_divisors positive).mpr (rightSub belongs)
  have apart : Disjoint left (right.image (fun d => d * p ^ (j + 1))) := by
    apply disjoint_left.mpr
    intro d oldMember newMember
    obtain ⟨k, _, rfl⟩ := mem_image.mp newMember
    have divides : p ^ (j + 1) ∣ u * p ^ j :=
      (Nat.dvd_mul_left _ _).trans (Nat.dvd_of_mem_divisors (leftSub oldMember))
    rw [pow_succ', Nat.mul_dvd_mul_iff_right (pow_pos prime.pos j)] at divides
    exact fresh divides
  refine ⟨_, union_subset oldSub newSub, ?_⟩
  rw [sum_union apart, sum_image (fun _ _ _ _ same => Nat.mul_right_cancel positive same),
    leftSum, ← sum_mul, rightSum]

/-- The Section 5 bound applies once, before adjoining the full prime power. -/
theorem CentralCoverage.mul_prime_pow (coverage : CentralCoverage u) (prime : p.Prime)
    (fresh : ¬p ∣ u) (fits : 2 * p ≤ σ[u] - 5) (a : ℕ) : CentralCoverage (u * p ^ a) := by
  have nonzero : u ≠ 0 := fun h => fresh (h ▸ dvd_zero p)
  have large : 6 ≤ σ[u] := by have := prime.two_le; omega
  induction a with
  | zero => simpa using coverage
  | succ j ih =>
    intro s lower upper
    rw [layer_sum prime fresh j] at upper
    obtain ⟨x, b, lo, hi, hit, eq⟩ := translate coverage nonzero large (pow_pos prime.pos _)
      (layer_room prime fits j) lower upper
    rw [← eq]
    exact add_layer prime fresh (ih x lo hi) hit

theorem CentralCoverage.mul_prime (coverage : CentralCoverage u) (prime : p.Prime)
    (fresh : ¬p ∣ u) (fits : 2 * p ≤ σ[u] - 5) : CentralCoverage (u * p) := by
  simpa using coverage.mul_prime_pow prime fresh fits 1

/-! ## The family `945m` -/

theorem sigma945_mul_lower (m : ℕ) : 1920 * m ≤ σ[945 * m] := by
  rw [← sum_multiples_add_outsideSum, sigma945]
  exact Nat.le_add_right _ _

theorem dense945_coverage (dense : TDense 11 m) (rough : Rough 7 m) :
    CentralCoverage (945 * m) := by
  refine dense.induction_prime_powers (P := fun u => CentralCoverage (945 * u))
    (by simpa using coverage945) ?_
  intro u p a initial covered prime divides _ before fits
  have large : 7 < p := by exact_mod_cast rough.gt prime divides
  have fresh : ¬p ∣ 945 * u := by
    intro bad
    rcases prime.dvd_mul.mp bad with left | right
    · have small : ∀ q ∈ (945 : ℕ).primeFactors, q ≤ 7 := by decide +kernel
      exact large.not_ge (small p (Nat.mem_primeFactors.mpr ⟨prime, left, by decide⟩))
    · exact (before p prime right).false
  have growth : p ≤ 11 * u := by exact_mod_cast fits
  have pos := initial.pos
  have lower := sigma945_mul_lower u
  rw [← Nat.mul_assoc]
  exact covered.mul_prime_pow prime fresh (by omega) a

theorem oddAbundant945_mul (rough : Rough 7 m) : oddAbundant (945 * m) := by
  have base : oddAbundant 945 := ⟨by decide, by rw [sigma945]; decide⟩
  apply base.mul_odd
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro divides
  have : 7 < (2 : ℕ) := by exact_mod_cast rough.gt Nat.prime_two divides
  omega

theorem dense945_representations (dense : TDense 11 m) (rough : Rough 7 m) :
    oddAbundant (945 * m) ∧ representable (945 * m) (945 * m - 1) ∧
      properSum (945 * m) (945 * m + 2) := by
  have coverage := dense945_coverage dense rough
  have abundant := oddAbundant945_mul rough
  have large := abundant.2
  have pos := dense.pos
  exact ⟨abundant, coverage _ (by omega) (by omega),
    properSum_of_missing_shift (coverage _ (by omega) (by omega)) (odd_misses_two abundant.1)⟩

/-- If `q ∣ r`, the proper divisor `r/q` alone would use up the entire
budget in the small-remainder condition unless `q > σ(a)`. -/
theorem prime_gt_sigma_of_gap {a r q : ℕ} (gap : σ[a] * (σ[r] - r) < r)
    (prime : q.Prime) (divides : q ∣ r) : σ[a] < q := by
  obtain ⟨k, eq⟩ := divides
  have positive := (Nat.zero_le _).trans_lt gap
  have factor : k ∣ r := ⟨q, eq.trans (Nat.mul_comm _ _)⟩
  have pos := Nat.pos_of_dvd_of_pos factor positive
  have small : k < r := by
    rw [eq]
    simpa using Nat.mul_lt_mul_of_pos_right prime.one_lt pos
  have member : k ∈ r.properDivisors := Nat.mem_properDivisors.mpr ⟨factor, small⟩
  have lower : k ≤ σ[r] - r := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_sub_cancel]
    exact single_le_sum (fun d _ => Nat.zero_le d) member
  exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left _ lower).trans_lt (gap.trans_eq eq))

/-- The gap in Section 5 suffices: it forces `r` to be odd and coprime to `945m`. -/
theorem dense945_coveredPair {r : ℕ} (dense : TDense 11 m) (rough : Rough 7 m)
    (gap : σ[945 * m] * (σ[r] - r) < r) : Split.CoveredPair (945 * m) r := by
  have pos := dense.pos
  have lower := sigma945_mul_lower m
  refine ⟨by omega, oddAbundant945_mul rough, dense945_coverage dense rough, ?_, ?_, gap⟩
  · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro divides
    have := prime_gt_sigma_of_gap gap Nat.prime_two divides
    omega
  · apply Nat.coprime_of_dvd
    intro q prime left right
    have := Nat.le_of_dvd (by omega : 0 < 945 * m) left
    exact (prime_gt_sigma_of_gap gap prime right).not_ge (by omega)

theorem dense945_coveredProducts_mul {r H : ℕ} (dense : TDense 11 m) (rough : Rough 7 m)
    (bound : r ≤ H) (gap : σ[945 * m] * (σ[r] - r) < r) :
    Split.coveredProducts H (945 * m * r) :=
  ⟨945 * m, r, rfl, bound, dense945_coveredPair dense rough gap⟩

/-- The case `r = 1` of the construction works for every positive window. -/
theorem dense945_coveredProducts {H : ℕ} (dense : TDense 11 m) (rough : Rough 7 m)
    (positive : 1 ≤ H) : Split.coveredProducts H (945 * m) := by
  simpa using dense945_coveredProducts_mul dense rough positive (by simp)

#print axioms coverage945
#print axioms CentralCoverage.iff_of_odd
#print axioms representable945_iff
#print axioms CentralCoverage.mul_prime
#print axioms CentralCoverage.mul_prime_pow
#print axioms sigma945_mul_lower
#print axioms dense945_coverage
#print axioms oddAbundant945_mul
#print axioms dense945_representations
#print axioms prime_gt_sigma_of_gap
#print axioms dense945_coveredPair
#print axioms dense945_coveredProducts_mul
#print axioms dense945_coveredProducts

end Sidep.ShiftedDivisors
