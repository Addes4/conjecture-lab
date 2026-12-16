module

public import Quota.Minimum.Words

/-! # Correctness of the truth-table primitives -/

@[expose] public section

namespace Sidep.Quota.Minimum

theorem every_iff {n : ℕ} {p : ℕ → Bool} :
    every n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    change (p n && every n p) = true ↔ _
    rw [Bool.and_eq_true, ih]
    exact ⟨fun ⟨e,h⟩ i lt => by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | l
      · exact e
      · exact h i l,
      fun h => ⟨h n (by omega), fun i lt => h i (by omega)⟩⟩

theorem word_bit (n : ℕ) (p : ℕ → Bool) (i : ℕ) :
    (word n p).testBit i = (decide (i < n) && p i) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    change (word n p ||| (if p n then 2^n else 0)).testBit i = _
    by_cases hi : i = n
    · subst i
      cases hp : p n <;> simp [Nat.testBit_or, ih, hp]
    · have eq : i < n+1 ↔ i < n := by omega
      cases p n <;> simp [Nat.testBit_or, ih, Ne.symm hi, eq]

theorem word_lt (n : ℕ) (p : ℕ → Bool) : word n p < 2^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    change word n p ||| (if p n then 2^n else 0) < 2^(n+1)
    have pos := Nat.two_pow_pos n
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [Nat.pow_succ]
      split <;> omega

theorem field_bit (a m j i : ℕ) :
    (field a m j).testBit i = (m.testBit (a*j+i) && decide (i < a)) := by
  rw [field, Nat.testBit_and, Nat.testBit_shiftRight, full, Nat.testBit_two_pow_sub_one]

theorem field_lt (a m j : ℕ) : field a m j < 2^a := by
  have h : field a m j ≤ full a := Nat.and_le_right
  unfold full at h
  have := Nat.two_pow_pos a
  omega

theorem full_bit (n i : ℕ) : (full n).testBit i = decide (i < n) :=
  Nat.testBit_two_pow_sub_one _ _

theorem universe_bit {z n : ℕ} (hz : z < 2^n) :
    (universeMask n).testBit z = true := by
  rw [universeMask, full_bit, decide_eq_true hz]

theorem force_eq (z : ℕ) (f : ℕ → ℕ) : force z f = f z := by
  cases z <;> rfl

theorem count_succ (i z : ℕ) :
    countBits (i+1) z = countBits i z + (if z.testBit i then 1 else 0) := rfl

theorem count_le (n z : ℕ) : countBits n z ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [count_succ]; split <;> omega

theorem count_eq (n z : ℕ) :
    countBits n z = ((Finset.range n).filter fun i => z.testBit i).card := by
  rw [Finset.card_filter]
  induction n with
  | zero => simp [countBits]
  | succ n ih =>
    rw [count_succ, Finset.sum_range_succ, ih]

theorem count_truncate (n m z : ℕ) :
    countBits m (full n &&& z) = countBits (min n m) z := by
  induction m with
  | zero => simp [countBits]
  | succ m ih =>
    rw [count_succ, ih, Nat.testBit_and, full_bit]
    by_cases h : m < n
    · rw [min_eq_right (by omega), min_eq_right (by omega), count_succ]
      simp [h]
    · simp [h, min_eq_left (show n ≤ m by omega), min_eq_left (show n ≤ m+1 by omega)]

/- Check the fixed population-count formula on all 12-bit arguments.
Splitting into two six-bit ranges keeps reduction depth small. -/
set_option maxHeartbeats 4000000 in
private theorem packed_ok :
    every 64 (fun hi => every 64 (fun lo =>
      packedCount (64*hi + lo) == countBits 12 (64*hi + lo))) = true := by
  decide +kernel

theorem weight_eq (n z : ℕ) : weight n z = countBits n z := by
  unfold weight
  split
  · rename_i small
    have bound : full n &&& z < 4096 := by
      have le : full n &&& z ≤ full n := Nat.and_le_left
      have upper : 2^n ≤ 4096 := Nat.pow_le_pow_right (by decide) small
      unfold full at le ⊢
      omega
    have h := every_iff.mp (every_iff.mp packed_ok ((full n &&& z)/64) (by omega))
      ((full n &&& z)%64) (by omega)
    simp only [Nat.div_add_mod, beq_iff_eq, count_truncate, min_eq_left small] at h
    exact h
  · rfl

theorem weight_full (n z : ℕ) : weight n (z &&& full n) = weight n z := by
  rw [weight_eq, weight_eq, Nat.and_comm, count_truncate, min_self]

theorem weight_mono {n u v : ℕ}
    (h : ∀ i < n, u.testBit i = true → v.testBit i = true) :
    weight n u ≤ weight n v := by
  simp only [weight_eq, count_eq]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hm, truth⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hm, h i (Finset.mem_range.mp hm) truth⟩

theorem weight_and (n u v : ℕ) : weight n (u &&& v) ≤ weight n v := by
  apply weight_mono
  intro i _ h
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  exact h.2

theorem weight_congr {n u v : ℕ}
    (h : ∀ i < n, u.testBit i = v.testBit i) : weight n u = weight n v := by
  apply Nat.le_antisymm <;> apply weight_mono
  · intro i hi; rw [h i hi]; exact id
  · intro i hi; rw [h i hi]; exact id

end Sidep.Quota.Minimum
