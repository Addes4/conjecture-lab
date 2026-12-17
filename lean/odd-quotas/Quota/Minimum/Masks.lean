module

public import Quota.Minimum.WordFacts

/-!
# Meaning of each bit of the parallel tables

`stripe` uses an integer division for speed. Check it against doubling
the table, then show that doubling gives the correct membership predicate.
All subsequent arguments follow one arbitrary bit through the computation.
-/

@[expose] public section

namespace Sidep.Quota.Minimum

private def doubleStripe : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, i =>
    if i == k then universeMask k <<< (2^k)
    else
      let low := doubleStripe k i &&& universeMask k
      low ||| (low <<< (2^k))

private theorem stripe_check :
    every 13 (fun n => every n (fun i => stripe n i == doubleStripe n i)) = true := by
  decide +kernel

private theorem upper_bit {n z : ℕ} (large : 2^n ≤ z) (small : z < 2^(n+1)) :
    z.testBit n = true := by
  have positive := Nat.two_pow_pos n
  have lt : z / 2^n < 2 := by
    rw [Nat.div_lt_iff_lt_mul positive]
    rw [Nat.pow_succ] at small
    omega
  have le : 1 ≤ z / 2^n := by rw [Nat.le_div_iff_mul_le positive]; simpa
  rw [Nat.testBit_eq_decide_div_mod_eq, show z / 2^n = 1 by omega]
  decide

private theorem double_bit {n i z : ℕ} (hi : i < n) (hz : z < 2^n) :
    (doubleStripe n i).testBit z = z.testBit i := by
  induction n generalizing z with
  | zero => omega
  | succ n ih =>
    have upper : z < 2^n * 2 := by simpa [Nat.pow_succ] using hz
    rw [doubleStripe]
    by_cases eq : i = n
    · subst i
      rw [beq_self_eq_true, ite_eq_left rfl, Nat.testBit_shiftLeft]
      by_cases low : z < 2^n
      · simp [Nat.testBit_lt_two_pow low, show ¬ z ≥ 2^n by omega]
      · rw [universe_bit (show z - 2^n < 2^n by omega), upper_bit (by omega) hz]
        simp [show z ≥ 2^n by omega]
    · have earlier : i < n := by omega
      simp only [beq_iff_eq, eq, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.testBit_and]
      by_cases low : z < 2^n
      · simp [universe_bit low, ih earlier low, show ¬ z ≥ 2^n by omega]
      · have small : z - 2^n < 2^n := by omega
        have same : (z - 2^n).testBit i = z.testBit i := by
          have md : z % 2^n = z - 2^n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt small]
          rw [← md, Nat.testBit_mod_two_pow]
          simp [earlier]
        have no : (universeMask n).testBit z = false := by
          simp [universeMask, full_bit, low]
        simp [universe_bit small, no, ih earlier small, same, show z ≥ 2^n by omega]

theorem stripe_bit {n i z : ℕ} (small : n ≤ 12) (hi : i < n) (hz : z < 2^n) :
    (stripe n i).testBit z = z.testBit i := by
  have h := every_iff.mp (every_iff.mp stripe_check n (by omega)) i hi
  rw [beq_iff_eq.mp h, double_bit hi hz]

private theorem below_aux_iff {n z : ℕ} (small : n ≤ 12) (hz : z < 2^n)
    (s k limit : ℕ) (hk : k ≤ n) :
    (belowAux n s k limit).testBit z = true ↔ countBits k (z &&& s) < limit := by
  induction k generalizing limit with
  | zero =>
    cases limit <;> simp [belowAux, countBits, universe_bit hz]
  | succ k ih =>
    have earlier : k < n := by omega
    have eq : belowAux n s (k+1) limit =
        if limit == 0 then 0
        else if k < limit - 1 then universeMask n
        else if s.testBit k then
          belowAux n s k (limit-1) |||
            ((universeMask n ^^^ stripe n k) &&& belowAux n s k limit)
        else belowAux n s k limit := rfl
    rw [eq]
    by_cases zero : limit = 0
    · simp [zero]
    by_cases many : k < limit-1
    · have lt : countBits (k+1) (z &&& s) < limit :=
        (count_le _ _).trans_lt (by omega)
      simp [zero, many, universe_bit hz, lt]
    have recur := fun lim => ih lim (by omega)
    rw [count_succ, Nat.testBit_and]
    cases s.testBit k <;> cases value : z.testBit k <;>
      simp [zero, many, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, universe_bit hz,
        stripe_bit small earlier hz, value, recur] <;> omega

theorem below_iff {n z : ℕ} (small : n ≤ 12) (hz : z < 2^n) (s limit : ℕ) :
    (below n s limit).testBit z = true ↔ weight n (z &&& s) < limit := by
  rw [below, force_eq, force_eq, weight_eq]
  exact below_aux_iff small hz _ _ _ le_rfl

theorem below_total {n z : ℕ} (small : n ≤ 12) (hz : z < 2^n) (limit : ℕ) :
    (below n (full n) limit).testBit z = true ↔ weight n z < limit := by
  rw [below_iff small hz, weight_full]

theorem at_least {n z : ℕ} (small : n ≤ 12) (hz : z < 2^n) (limit : ℕ) :
    (universeMask n ^^^ below n (full n) limit).testBit z = true ↔
      limit ≤ weight n z := by
  have h := below_total small hz limit
  rw [Nat.testBit_xor, universe_bit hz]
  cases he : (below n (full n) limit).testBit z <;> simp [he] at h ⊢ <;> omega

private theorem parity_aux_iff {n z : ℕ} (small : n ≤ 12) (hz : z < 2^n)
    (k : ℕ) (hk : k ≤ n) :
    (parityAux n k).testBit z = true ↔ countBits k z % 2 = 1 := by
  induction k with
  | zero => simp [parityAux, countBits]
  | succ k ih =>
    change (parityAux n k ^^^ stripe n k).testBit z = true ↔ _
    rw [Nat.testBit_xor, stripe_bit small hk hz, count_succ]
    specialize ih (by omega)
    cases h : (parityAux n k).testBit z <;> cases v : z.testBit k <;>
      simp [h] at ih ⊢ <;> omega

theorem oddMask_iff {n z : ℕ} (small : n ≤ 12) (hz : z < 2^n) :
    (oddMask n).testBit z = true ↔ Odd (weight n z) := by
  rw [oddMask, parity_aux_iff small hz n le_rfl, weight_eq, Nat.odd_iff]

theorem minorities_iff {n z : ℕ} (small : n ≤ 12) (hz : z < 2^n) (s k : ℕ) :
    (minorities n s k).testBit z = true ↔
    weight n (z &&& s) ≤ k ∧ 2 * weight n (z &&& s) < weight n z := by
  induction k with
  | zero =>
    change (0 ||| (below n s 1 &&& (universeMask n ^^^ below n (full n) 1))).testBit z =
      true ↔ _
    rw [Nat.zero_or, Nat.testBit_and, Bool.and_eq_true, below_iff small hz, at_least small hz]
    omega
  | succ k ih =>
    change (minorities n s k ||| (below n s (k+2) &&&
      (universeMask n ^^^ below n (full n) (2*(k+1)+1)))).testBit z = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_and, Bool.and_eq_true,
      below_iff small hz, at_least small hz]
    omega

theorem weight_sideB (a b : ℕ) : weight (a+b) (sideB a b) = b := by
  have eq : (Finset.range (a+b)).filter (fun i => (sideB a b).testBit i) =
      Finset.range (a+b) \ Finset.range a := by
    ext i
    by_cases lt : i < a+b <;> simp [sideB, Nat.testBit_xor, full_bit, lt]
  rw [weight_eq, count_eq, eq, Finset.card_sdiff_of_subset
    (Finset.range_mono (show a ≤ a+b by omega)), Finset.card_range, Finset.card_range]
  omega

theorem minority_odd {n z s k : ℕ} (small : n ≤ 12) (hz : z < 2^n)
    (odd : Odd (weight n z)) (size : weight n s = k) :
    (minorities n s k).testBit z = true ↔ weight n (z &&& s) ≤ weight n z / 2 := by
  rw [minorities_iff small hz]
  have := weight_and n z s
  rw [Nat.odd_iff] at odd
  omega

end Sidep.Quota.Minimum
