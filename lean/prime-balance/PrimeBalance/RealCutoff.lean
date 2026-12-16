module

public import PrimeBalance.Arithmetic
public import PrimeBalance.Euler

/-!
# Prime balance at a real cutoff

Only the actual solutions are integers bounded by `⌊X⌋₊`. A negative formal
exponent can give a nonintegral size, so the relaxed count tests the real
cost directly. The ceiling used to bound the search does not enter this test.
-/

@[expose] public section

namespace Sidep.PrimeBalance

open Finset

noncomputable section

def cost (q m : ℕ) : ℝ :=
  (balance m : ℝ) + Real.log m / Real.log q

def budget (q : ℕ) (X : ℝ) : ℝ :=
  Real.log X / Real.log q - ((q : ℝ) - 1)

variable {q m : ℕ} {X y : ℝ}

private theorem log_base_pos (hq : q.Prime) : 0 < Real.log q :=
  Real.log_pos (by exact_mod_cast hq.one_lt)

/-- Each prime charges its entry cost once and `costStep` for every copy. -/
theorem cost_eq_sum (hq : q.Prime) (m : ℕ) :
    cost q m = ∑ p ∈ m.primeFactors, ((p : ℝ) - 1 + costStep q p * m.factorization p) := by
  have hlog : Real.log m = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  unfold cost balance primeSum bigOmega
  rw [hlog, card_eq_sum_ones]
  push_cast
  simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  rw [costStep, Real.log_div hp' hq', sub_div, div_self (log_base_pos hq).ne', div_eq_mul_inv]
  ring

/-- The same cost in the notation of the local Euler factors. -/
theorem cost_eq_sum_primeExponentCost (hq : q.Prime) (m : ℕ) :
    cost q m = ∑ p ∈ m.primeFactors, primeExponentCost q p (m.factorization p) := by
  rw [cost_eq_sum hq]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hprime, hd, hm⟩ := Nat.mem_primeFactors.mp hp
  rw [primeExponentCost, ite_eq_right (hprime.factorization_pos_of_dvd hm hd).ne']

theorem cost_nonneg (hq : q.Prime) (hm : rough q m) : 0 ≤ cost q m := by
  rw [cost_eq_sum_primeExponentCost hq]
  exact sum_nonneg fun p hp => primeExponentCost_nonneg hq.one_lt (hm.2 p hp) _

/-! ## Signed powers and the two cutoffs -/

/-- The cross-product comparison agrees with the real power for either sign. -/
theorem primeUnder_iff_real (hq : q.Prime) {limit : ℕ} {e : ℤ} :
    primeUnder q limit m e ↔ (q : ℝ) ^ e * m ≤ (limit : ℝ) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have quotient : (q : ℝ) ^ e = (q : ℝ) ^ e.toNat / (q : ℝ) ^ (-e).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hq'.ne',
      show (e.toNat : ℤ) - ((-e).toNat : ℤ) = e by omega]
  rw [primeUnder, quotient, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hq' _)]
  norm_cast

private theorem signed_size_iff (hq : q.Prime) (hm : 0 < m) (hX : 0 < X) (e : ℤ) :
    (q : ℝ) ^ e * m ≤ X ↔ (e : ℝ) + Real.log m / Real.log q ≤ Real.log X / Real.log q := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [← Real.log_le_log_iff (mul_pos (zpow_pos hq' e) hm') hX,
    ← div_le_div_iff_of_pos_right (log_base_pos hq), Real.log_mul (zpow_ne_zero e hq'.ne') hm'.ne',
    Real.log_zpow, add_div, mul_div_cancel_right₀ _ (log_base_pos hq).ne']

theorem cost_le_log_iff (hq : q.Prime) (hm : 0 < m) (hX : 0 < X) :
    cost q m ≤ Real.log X / Real.log q ↔ (q : ℝ) ^ balance m * m ≤ X :=
  (signed_size_iff hq hm hX (balance m)).symm

/-- The relaxed comparison retains the full signed exponent, even when it is negative. -/
theorem cost_le_budget_iff (hq : q.Prime) (hm : 0 < m) (hX : 0 < X) :
    cost q m ≤ budget q X ↔ (q : ℝ) ^ ((q : ℤ) - 1 + balance m) * m ≤ X := by
  rw [budget, le_sub_iff_add_le, add_comm (cost q m), cost, signed_size_iff hq hm hX,
    Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one, add_assoc]

theorem cost_le_budget_iff_primeLift (hq : q.Prime) (hm : 0 < m) (hX : 0 < X)
    (threshold : 2 - (q : ℤ) ≤ balance m) :
    cost q m ≤ budget q X ↔ (primeLift q m : ℝ) ≤ X := by
  rw [cost_le_budget_iff hq hm hX, primeLift, Nat.cast_mul, Nat.cast_pow, ← zpow_natCast,
    Int.toNat_of_nonneg (show 0 ≤ (q : ℤ) - 1 + balance m by omega)]

/-! ## Finite real sublevel sets -/

theorem relaxedAt_bound (hq : q.Prime) (hm : rough q m) (fits : cost q m ≤ y) :
    m ≤ ⌈Real.exp (y * Real.log q)⌉₊ ^ (q * (q - 1) + 1) := by
  refine primeUnder_bound (e := balance m) hq hm ?_ le_rfl
  rw [primeUnder_iff_real hq]
  refine le_trans ?_ (Nat.le_ceil (Real.exp (y * Real.log q)))
  rw [← cost_le_log_iff hq hm.1 (Real.exp_pos _), Real.log_exp,
    mul_div_cancel_right₀ _ (log_base_pos hq).ne']
  exact fits

/-- The set counted by `B_q(y)`. Its range is only a finite search bound. -/
def relaxedAt (q : ℕ) (y : ℝ) : Finset ℕ := by
  classical
  exact (range (⌈Real.exp (y * Real.log q)⌉₊ ^ (q * (q - 1) + 1) + 1)).filter fun m =>
    rough q m ∧ cost q m ≤ y

theorem in_relaxedAt (hq : q.Prime) :
    m ∈ relaxedAt q y ↔ rough q m ∧ cost q m ≤ y := by
  classical
  rw [relaxedAt, mem_filter, mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => h.2, fun h => ⟨relaxedAt_bound hq h.1 h.2, h⟩⟩

theorem relaxedAt_mono (hq : q.Prime) {z : ℝ} (hyz : y ≤ z) :
    relaxedAt q y ⊆ relaxedAt q z := by
  intro m hm
  obtain ⟨hr, hc⟩ := (in_relaxedAt hq).mp hm
  exact (in_relaxedAt hq).mpr ⟨hr, hc.trans hyz⟩

/-! ## The actual count and the two branches of (4) -/

theorem in_primeMembers_floor (hX : 1 ≤ X) :
    m ∈ primeMembers q ⌊X⌋₊ ↔ (m : ℝ) ≤ X ∧ member m ∧ ∀ p ∈ m.primeFactors, q ≤ p := by
  rw [in_primeMembers, Nat.le_floor_iff (zero_le_one.trans hX)]

theorem primeValidLifts_floor (hq : q.Prime) (hX : 1 ≤ X) :
    primeValidLifts q ⌊X⌋₊ =
      (relaxedAt q (budget q X)).filter fun m => 2 - (q : ℤ) ≤ balance m := by
  have hpos := zero_lt_one.trans_le hX
  ext m
  rw [in_primeValidLifts hq, mem_filter, in_relaxedAt hq, and_assoc,
    and_comm (a := cost q m ≤ budget q X)]
  refine and_congr_right fun hm => and_congr_right fun threshold => ?_
  rw [primeUnder_lift threshold, Nat.le_floor_iff hpos.le,
    cost_le_budget_iff_primeLift hq hm.1 hpos threshold]

theorem primeAbsent_floor (hq : q.Prime) (hX : 1 ≤ X) :
    primeAbsent q ⌊X⌋₊ =
      (relaxedAt q (budget q X + ((q : ℝ) - 1))).filter fun m => balance m = 0 := by
  have hpos := zero_lt_one.trans_le hX
  ext m
  rw [in_primeAbsent hq, mem_filter, in_relaxedAt hq, and_assoc,
    and_comm (a := cost q m ≤ budget q X + ((q : ℝ) - 1))]
  refine and_congr_right fun hm => and_congr_right fun zero => ?_
  rw [budget, sub_add_cancel, cost_le_log_iff hq hm.1 hpos, zero, primeUnder_zero,
    Nat.le_floor_iff hpos.le, zpow_zero, one_mul]

/-- Equation (4): count positive lifts and solutions in which `q` is absent. -/
theorem real_exact_count (hq : q.Prime) (hX : 1 ≤ X) :
    (primeMembers q ⌊X⌋₊).card =
      ((relaxedAt q (budget q X)).filter fun m => 2 - (q : ℤ) ≤ balance m).card +
      ((relaxedAt q (budget q X + ((q : ℝ) - 1))).filter fun m => balance m = 0).card := by
  rw [prime_exact_count hq, primeValidLifts_floor hq hX, primeAbsent_floor hq hX]

/-! ## Exact discrepancy and (5) -/

theorem real_relaxed_split (q : ℕ) (y : ℝ) :
    (relaxedAt q y).card =
      ((relaxedAt q y).filter fun m => 2 - (q : ℤ) ≤ balance m).card +
      ((relaxedAt q y).filter fun m => balance m ≤ 1 - (q : ℤ)).card := by
  have complement : ((relaxedAt q y).filter fun m => balance m ≤ 1 - (q : ℤ)) =
      (relaxedAt q y).filter fun m => ¬ 2 - (q : ℤ) ≤ balance m := by
    ext m
    rw [mem_filter, mem_filter]
    exact and_congr_right fun _ => by omega
  rw [complement, card_filter_add_card_filter_not]

/-- `B_q(y_q) - A_{≥q}(X)` is the discarded count minus the absent count. -/
theorem real_discrepancy (hq : q.Prime) (hX : 1 ≤ X) :
    ((relaxedAt q (budget q X)).card : ℝ) - (primeMembers q ⌊X⌋₊).card =
      (((relaxedAt q (budget q X)).filter fun m => balance m ≤ 1 - (q : ℤ)).card : ℝ) -
      ((relaxedAt q (budget q X + ((q : ℝ) - 1))).filter fun m => balance m = 0).card := by
  rw [real_relaxed_split, real_exact_count hq hX, Nat.cast_add, Nat.cast_add,
    add_sub_add_left_eq_sub]

/-- Equation (5): both corrections lie in the same larger sublevel set with `D ≤ 0`. -/
theorem real_finite_error (hq : q.Prime) (hX : 1 ≤ X) :
    |((primeMembers q ⌊X⌋₊).card : ℝ) - (relaxedAt q (budget q X)).card| ≤
      ((relaxedAt q (budget q X + ((q : ℝ) - 1))).filter fun m => balance m ≤ 0).card := by
  have hq1 := hq.one_lt
  have larger : budget q X ≤ budget q X + ((q : ℝ) - 1) :=
    le_add_of_nonneg_right (sub_nonneg.mpr (by exact_mod_cast hq1.le))
  rw [abs_sub_comm, real_discrepancy hq hX, abs_sub_le_iff]
  constructor
  · refine (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro m hm
    obtain ⟨inside, sign⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨relaxedAt_mono hq larger inside, by omega⟩
  · refine (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro m hm
    obtain ⟨inside, zero⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨inside, zero.le⟩

#print axioms cost_eq_sum
#print axioms cost_eq_sum_primeExponentCost
#print axioms primeUnder_iff_real
#print axioms cost_le_budget_iff
#print axioms cost_le_budget_iff_primeLift
#print axioms in_relaxedAt
#print axioms real_exact_count
#print axioms real_discrepancy
#print axioms real_finite_error

end

end Sidep.PrimeBalance
