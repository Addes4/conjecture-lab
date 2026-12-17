module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recovering the signed endpoint vector from one rational identity.
If Q has coefficients q on [0,W), `edge q W` gives the coefficients of (1-X)Q.
The support of (1-X)Q, not the length W of Q, controls the exponent in the bound.
-/

@[expose] public section

namespace Sidep.Bonsai
open Finset

def edge (q : ℕ → ℤ) (width j : ℕ) : ℤ :=
  ∑ i ∈ range width, q i * ((if j = i then 1 else 0) - (if j = i + 1 then 1 else 0))

def support (q : ℕ → ℤ) (width : ℕ) : Finset ℕ :=
  (range (width + 1)).filter fun j => edge q width j ≠ 0

def weighted (q : ℕ → ℤ) (width : ℕ) (base : ℤ) (test : ℕ → ℤ) : ℚ :=
  ∑ i ∈ range width, (q i : ℚ) * (test i : ℚ) / ↑(base + (i : ℤ) + 1)

private theorem integral_test {q : ℕ → ℤ} {width : ℕ} {base : ℤ}
    (positive : 0 < base) (zero : weighted q width base (fun _ => 1) = 0)
    (test : ℕ → ℤ) (value : ℤ)
    (congruence : ∀ i : ℕ, value ≡ test i [ZMOD base + (i : ℤ) + 1]) :
    ∃ result : ℤ, weighted q width base test = (result : ℚ) := by
  choose quotient eqn using fun i => (congruence i).dvd
  refine ⟨∑ i ∈ range width, q i * quotient i, ?_⟩
  calc
    _ = (value : ℚ) * weighted q width base (fun _ => 1) +
        ((∑ i ∈ range width, q i * quotient i : ℤ) : ℚ) := by
      unfold weighted
      rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have eqi : test i = value + (base + (i : ℤ) + 1) * quotient i := by
        linarith [eqn i]
      have den : 0 < (base : ℚ) + i + 1 := by positivity
      rw [eqi]
      push_cast
      field_simp
    _ = _ := by rw [zero, mul_zero, zero_add]

/-- Congruent evaluations of a bounded test give an integer of magnitude less than one. -/
theorem small_test {q : ℕ → ℤ} {width : ℕ} {base : ℤ}
    (positive : 0 < base) (zero : weighted q width base (fun _ => 1) = 0)
    (test : ℕ → ℤ) (value bound : ℤ)
    (congruence : ∀ i : ℕ, value ≡ test i [ZMOD base + (i : ℤ) + 1])
    (size : ∀ i < width, |q i * test i| ≤ bound)
    (big : (width : ℤ) * bound < base) :
    weighted q width base test = 0 := by
  obtain ⟨result, integer⟩ := integral_test positive zero test value congruence
  have positiveQ : 0 < (base : ℚ) := by exact_mod_cast positive
  have small : |weighted q width base test| < 1 := by
    apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _i ∈ range width, (bound : ℚ) / base := by
        apply Finset.sum_le_sum
        intro i hi
        have smaller : |(q i : ℚ) * (test i : ℚ)| ≤ (bound : ℚ) := by
          exact_mod_cast size i (mem_range.mp hi)
        rw [abs_div, abs_of_pos (by positivity : 0 < ((base + (i : ℤ) + 1 : ℤ) : ℚ))]
        apply le_trans (div_le_div_of_nonneg_left (abs_nonneg _) positiveQ (by push_cast; linarith))
        exact div_le_div_of_nonneg_right smaller positiveQ.le
      _ < 1 := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, div_lt_one positiveQ]
        exact_mod_cast big
  rw [integer] at small ⊢
  have boundInt : |result| < 1 := by exact_mod_cast small
  have : result = 0 := Int.eq_zero_of_abs_lt_dvd (one_dvd _) boundInt
  simp [this]

private def separator (indices : Finset ℕ) (z : ℤ) : ℤ :=
  ∏ j ∈ indices, (z - (j : ℤ))

private theorem separator_congr (indices : Finset ℕ) {x y modulus : ℤ}
    (same : x ≡ y [ZMOD modulus]) :
    separator indices x ≡ separator indices y [ZMOD modulus] := by
  unfold separator
  induction indices using Finset.induction_on with
  | empty => simp
  | @insert j indices absent ih =>
    rw [prod_insert absent, prod_insert absent]
    exact (same.sub (Int.ModEq.refl _)).mul ih

private theorem separator_bound {width : ℕ} {indices : Finset ℕ}
    (within : ∀ j ∈ indices, j ≤ width) (x : ℕ) (hx : x ≤ width) :
    |separator indices x| ≤ (width : ℤ) ^ indices.card := by
  rw [separator, abs_prod, ← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro j hj
  have := within j hj
  rw [abs_le]
  omega

private theorem unweighted_test {q : ℕ → ℤ} {width terms : ℕ} {base : ℤ}
    (wide : 0 < width) (coeff : ∀ i < width, |q i| ≤ (terms : ℤ))
    (big : (width : ℤ) * (terms * (width : ℤ)^terms) < base)
    (zero : weighted q width base (fun _ => 1) = 0)
    {indices : Finset ℕ} (within : ∀ j ∈ indices, j ≤ width)
    (few : indices.card < terms) (shift : ℕ) (one : shift ≤ 1) :
    ∑ i ∈ range width, q i * separator indices ↑(i + shift) = 0 := by
  have pos : 0 < base := lt_of_le_of_lt (by positivity) big
  have widthOne : 1 ≤ (width : ℤ) := by omega
  let test (i : ℕ) := separator indices ↑(i + shift)
  let value := separator indices (-base - 1 + shift)
  have congruence (i : ℕ) : value ≡ test i [ZMOD base + (i : ℤ) + 1] := by
    apply separator_congr
    rw [Int.modEq_iff_dvd]
    exact ⟨1, by push_cast; ring⟩
  have size (i : ℕ) (hi : i < width) : |test i| ≤ (width : ℤ)^indices.card :=
    separator_bound within (i + shift) (by omega)
  have first : weighted q width base test = 0 := by
    apply small_test pos zero test value _ congruence _ big
    intro i hi
    rw [abs_mul]
    exact mul_le_mul (coeff i hi)
      ((size i hi).trans (pow_le_pow_right₀ widthOne few.le)) (abs_nonneg _) (by positivity)
  let second (i : ℕ) := ((i : ℤ) + 1) * test i
  have secondCongr (i : ℕ) : -base * value ≡ second i [ZMOD base + (i : ℤ) + 1] := by
    have linear : -base ≡ (i : ℤ) + 1 [ZMOD base + (i : ℤ) + 1] :=
      Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
    exact linear.mul (congruence i)
  have next : weighted q width base second = 0 := by
    apply small_test pos zero second (-base * value) _ secondCongr _ big
    intro i hi
    have productBound : |second i| ≤ (width : ℤ) ^ terms := by
      rw [show second i = ((i : ℤ) + 1) * test i from rfl, abs_mul]
      calc
        _ ≤ (width : ℤ) * (width : ℤ)^indices.card :=
          mul_le_mul (by rw [abs_le]; omega) (size i hi) (abs_nonneg _) (by positivity)
        _ = (width : ℤ)^(indices.card + 1) := by rw [pow_succ, mul_comm]
        _ ≤ (width : ℤ)^terms := pow_le_pow_right₀ widthOne few
    rw [abs_mul]
    exact mul_le_mul (coeff i hi) productBound (abs_nonneg _) (by positivity)
  have cancel : ((∑ i ∈ range width, q i * test i : ℤ) : ℚ) =
      (base : ℚ) * weighted q width base test + weighted q width base second := by
    unfold weighted
    rw [Int.cast_sum, Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have den : 0 < (base : ℚ) + i + 1 := by positivity
    dsimp [second]
    push_cast
    field_simp
    ring
  rw [first, next, mul_zero, add_zero] at cancel
  exact_mod_cast cancel

private theorem edge_pairing (q : ℕ → ℤ) (width : ℕ) (test : ℕ → ℤ) :
    ∑ j ∈ support q width, edge q width j * test j =
    ∑ i ∈ range width, q i * (test i - test (i + 1)) := by
  have expand : ∑ j ∈ support q width, edge q width j * test j =
      ∑ j ∈ range (width+1), edge q width j * test j := by
    apply sum_subset (filter_subset _ _)
    intro j hj outside
    have absent : edge q width j = 0 := by
      by_contra ne
      exact outside (mem_filter.mpr ⟨hj, ne⟩)
    simp [absent]
  rw [expand]
  unfold edge
  simp_rw [sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  have inside := mem_range.mp hi
  have next : i + 1 ∈ range (width + 1) := mem_range.mpr (by omega)
  have current : i ∈ range (width + 1) := mem_range.mpr (by omega)
  simp [mul_sub, sub_mul, ite_mul, mul_ite, sum_sub_distrib, current, next]

/-- A sparse signed endpoint vector is recovered from a single weighted sum
of its partial sums. `terms` bounds the support size and each partial sum. -/
theorem sparse_depth_recovery {q : ℕ → ℤ} {width terms : ℕ} {base : ℤ}
    (wide : 0 < width) (coeff : ∀ i < width, |q i| ≤ (terms : ℤ))
    (sparse : (support q width).card ≤ terms)
    (big : (width : ℤ) * (terms * (width : ℤ)^terms) < base)
    (zero : weighted q width base (fun _ => 1) = 0) :
    ∀ j ≤ width, edge q width j = 0 := by
  intro j hj
  by_contra nonzero
  let points := support q width
  have member : j ∈ points := mem_filter.mpr ⟨mem_range.mpr (by omega), nonzero⟩
  let others := points.erase j
  have within (i : ℕ) (hi : i ∈ others) : i ≤ width := by
    have := mem_range.mp (mem_filter.mp (mem_erase.mp hi).2).1
    omega
  have few : others.card < terms :=
    lt_of_lt_of_le (Finset.card_erase_lt_of_mem member) sparse
  have vanishes : ∑ i ∈ points, edge q width i * separator others i = 0 := by
    rw [show points = support q width from rfl, edge_pairing]
    simp only [mul_sub, sum_sub_distrib]
    have atZero := unweighted_test wide coeff big zero within few 0 (by omega)
    have atOne := unweighted_test wide coeff big zero within few 1 (by omega)
    simpa using sub_eq_zero.mpr (atZero.trans atOne.symm)
  rw [sum_eq_single_of_mem j member] at vanishes
  · apply (mul_ne_zero nonzero _) vanishes
    apply prod_ne_zero_iff.mpr
    intro i hi
    have := (mem_erase.mp hi).1
    omega
  · intro i hi different
    have kept : i ∈ others := mem_erase.mpr ⟨different, hi⟩
    rw [separator, Finset.prod_eq_zero kept (by simp), mul_zero]

end Sidep.Bonsai
