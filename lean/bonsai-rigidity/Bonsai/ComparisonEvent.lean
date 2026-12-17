module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A comparison event under a uniform labelling.

With no upper constraints, symmetry makes each vertex equally likely to have
the largest label in a fixed set. Adding an upper constraint subtracts the
event in which that vertex lies below the threshold instead. The integral
satisfies the same recurrence, so no continuous random labels are needed.
-/

@[expose] public section
noncomputable section
namespace Sidep.Bonsai

open Finset MeasureTheory

private def comparisonMoment (a b : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..1, y ^ a * (1 - y) ^ b

private theorem comparisonMoment_zero (a : ℕ) :
    comparisonMoment a 0 = 1 / ((a : ℝ) + 1) := by
  simp only [comparisonMoment, pow_zero, mul_one]
  have derivative (y : ℝ) :
      HasDerivAt (fun x : ℝ => x ^ (a + 1)) (((a : ℝ) + 1) * y ^ a) y := by
    convert (hasDerivAt_id' y).pow (a + 1) using 1
    simp
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (f := fun x : ℝ => x ^ (a + 1))
    (f' := fun y : ℝ => ((a : ℝ) + 1) * y ^ a) (fun y _ => derivative y)
    ((continuous_const.mul (continuous_id.pow a)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at integral
  apply (eq_div_iff (by positivity : ((a : ℝ) + 1) ≠ 0)).mpr
  rw [mul_comm]
  simpa using integral

private theorem comparisonMoment_succ (a b : ℕ) :
    comparisonMoment a (b + 1) = comparisonMoment a b - comparisonMoment (a + 1) b := by
  have integrable (k : ℕ) :
      IntervalIntegrable (fun y : ℝ => y ^ k * (1 - y) ^ b) volume 0 1 :=
    ((continuous_id.pow k).mul ((continuous_const.sub continuous_id).pow b)).intervalIntegrable _ _
  unfold comparisonMoment
  rw [← intervalIntegral.integral_sub (integrable a) (integrable (a + 1))]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [pow_succ]
  ring

variable {V : Type*} [Fintype V]

section Labellings

variable [DecidableEq V]

local notation "Labelling" => (V ≃ Fin (Fintype.card V))

private def maximumIndicator (vertices : Finset V) (label : Labelling) (v : V) : ℝ :=
  if ∀ u ∈ vertices, label u ≤ label v then 1 else 0

private theorem maximum_sum_eq (vertices : Finset V) {v w : V}
    (hv : v ∈ vertices) (hw : w ∈ vertices) :
    (∑ label, maximumIndicator vertices label v) =
      ∑ label, maximumIndicator vertices label w := by
  let swapLabels : Equiv.Perm Labelling :=
    (Equiv.swap v w).equivCongr (Equiv.refl _)
  have stays (u : V) (hu : u ∈ vertices) : Equiv.swap v w u ∈ vertices := by
    by_cases left : u = v
    · simpa [left] using hw
    by_cases right : u = w
    · simpa [right] using hv
    rw [Equiv.swap_apply_of_ne_of_ne left right]
    exact hu
  apply Fintype.sum_equiv swapLabels
  intro label
  have same : (∀ u ∈ vertices, label u ≤ label v) ↔
      ∀ u ∈ vertices, swapLabels label u ≤ swapLabels label w := by
    simp only [swapLabels, Equiv.equivCongr_apply_apply, Equiv.refl_apply,
      Equiv.symm_swap, Equiv.swap_apply_right]
    constructor
    · exact fun h u hu => h _ (stays u hu)
    · intro h u hu
      simpa using h _ (stays u hu)
  exact if_congr same rfl rfl

private theorem uniform_maximum (vertices : Finset V) {v : V} (hv : v ∈ vertices) :
    (∑ label, maximumIndicator vertices label v) / (Fintype.card Labelling : ℝ) =
      1 / vertices.card := by
  have unique (label : Labelling) : (∑ w ∈ vertices, maximumIndicator vertices label w) = 1 := by
    obtain ⟨w, hw, largest⟩ := vertices.exists_max_image label ⟨v, hv⟩
    rw [sum_eq_single_of_mem w hw]
    · exact ite_eq_left largest
    · intro u hu different
      apply ite_eq_right
      intro other
      exact different (label.injective (le_antisymm (largest u hu) (other w hw)))
  have total : (vertices.card : ℝ) * (∑ label, maximumIndicator vertices label v) =
      (Fintype.card Labelling : ℝ) := by
    calc
      _ = ∑ _w ∈ vertices, ∑ label, maximumIndicator vertices label v := by simp
      _ = ∑ w ∈ vertices, ∑ label, maximumIndicator vertices label w :=
        sum_congr rfl fun _ hw => maximum_sum_eq vertices hv hw
      _ = ∑ label : Labelling, ∑ w ∈ vertices, maximumIndicator vertices label w := sum_comm
      _ = _ := by simp [unique]
  let _ : Nonempty Labelling := ⟨Fintype.equivFin V⟩
  have labels : (Fintype.card Labelling : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have size : (vertices.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨v, hv⟩).ne'
  apply (div_eq_div_iff labels size).mpr
  simpa only [one_mul, mul_one, mul_comm] using total

private def comparisonAverage (A B : Finset V) (v : V) : ℝ :=
  (∑ label : Labelling, if (∀ a ∈ A, label a < label v) ∧ (∀ b ∈ B, label v < label b)
    then (1 : ℝ) else 0) / (Fintype.card Labelling : ℝ)

private theorem comparisonAverage_empty (A : Finset V) (v : V) (ha : v ∉ A) :
    comparisonAverage A ∅ v = 1 / ((A.card : ℝ) + 1) := by
  have strict (label : Labelling) :
      (∀ a ∈ A, label a ≤ label v) ↔ ∀ a ∈ A, label a < label v := by
    constructor
    · intro below a member
      exact lt_of_le_of_ne (below a member) (label.injective.ne fun eq => ha (eq ▸ member))
    · exact fun below a member => (below a member).le
  simpa [comparisonAverage, maximumIndicator, ha, strict] using
    uniform_maximum (insert v A) (mem_insert_self v A)

private theorem comparisonAverage_insert (A B : Finset V) (v w : V) (different : w ≠ v) :
    comparisonAverage A (insert w B) v =
      comparisonAverage A B v - comparisonAverage (insert w A) B v := by
  unfold comparisonAverage
  rw [← sub_div, ← sum_sub_distrib]
  apply congrArg (fun x : ℝ => x / (Fintype.card Labelling : ℝ))
  apply sum_congr rfl
  intro label _
  rcases lt_or_gt_of_ne (label.injective.ne different) with lower | higher
  · simp [lower, not_lt_of_ge lower.le]
  · simp [higher, not_lt_of_ge higher.le]

/-- The uniform average of the strict comparison indicator over all bijections. -/
theorem comparison_event_average (A B : Finset V) (v : V)
    (ha : v ∉ A) (hb : v ∉ B) (hd : Disjoint A B) :
    (∑ label : Labelling, if (∀ a ∈ A, label a < label v) ∧ (∀ b ∈ B, label v < label b)
      then (1 : ℝ) else 0) / (Fintype.card Labelling : ℝ) =
    ∫ y in (0 : ℝ)..1, y ^ A.card * (1 - y) ^ B.card := by
  change comparisonAverage A B v = comparisonMoment A.card B.card
  induction B using Finset.induction_on generalizing A with
  | empty => rw [comparisonAverage_empty A v ha, card_empty, comparisonMoment_zero]
  | @insert w B hw ih =>
    rw [disjoint_insert_right] at hd
    rw [mem_insert, not_or] at hb
    rw [comparisonAverage_insert A B v w (Ne.symm hb.1), card_insert_of_notMem hw,
      comparisonMoment_succ, ih A ha hb.2 hd.2,
      ih (insert w A) (by simp [hb.1, ha]) hb.2 (disjoint_insert_left.mpr ⟨hw, hd.2⟩),
      card_insert_of_notMem hd.1]

end Labellings

/-- For a uniform labelling of `n` vertices, the probability that every vertex
of `A` lies below `v` and every vertex of `B` above it is the indicated integral.
The other vertices are unrestricted. The numerator counts favourable bijections. -/
theorem comparison_event_integral {n : ℕ} (size : Fintype.card V = n)
    (A B : Finset V) (v : V) (ha : v ∉ A) (hb : v ∉ B) (hd : Disjoint A B) :
    (Nat.card {label : V ≃ Fin n //
      (∀ a ∈ A, label a < label v) ∧ (∀ b ∈ B, label v < label b)} : ℝ) / n.factorial =
    ∫ y in (0 : ℝ)..1, y ^ A.card * (1 - y) ^ B.card := by
  classical
  subst n
  have average := comparison_event_average A B v ha hb hd
  rw [sum_boole, Fintype.card_equiv (Fintype.equivFin V)] at average
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact average

end Sidep.Bonsai
