module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interpolation and separation of a translated numerator at a pole.
The inputs are integer polynomials obtained *after* clearing the common factorial.
-/

@[expose] public section

namespace Sidep.Bonsai
open Polynomial

/-- A piece of the first-difference comparison on a gap between breakpoints. -/
structure Gap (poles samples : Finset ℤ) (piece : ℤ → ℤ[X]) (degreeBound : ℕ) : Prop where
  degree : ∀ p ∈ poles, (piece p).natDegree ≤ degreeBound
  length : degreeBound + poles.card < samples.card
  regular : ∀ k ∈ samples, ∀ p ∈ poles, k + p ≠ 0
  vanishes : ∀ k ∈ samples, ∑ p ∈ poles, ((↑((piece p).eval k) : ℚ) / ↑(k + p)) = 0

private noncomputable def cleared (poles : Finset ℤ) (piece : ℤ → ℤ[X]) : ℤ[X] :=
  ∑ p ∈ poles, piece p * ∏ j ∈ poles.erase p, (X + C j)

private theorem cleared_zero {poles samples : Finset ℤ} {piece : ℤ → ℤ[X]} {d : ℕ}
    (gap : Gap poles samples piece d) : cleared poles piece = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ samples
  · intro k hk
    suffices zero : (((cleared poles piece).eval k : ℤ) : ℚ) = 0 by exact_mod_cast zero
    calc
      _ = (∑ p ∈ poles, ((↑((piece p).eval k) : ℚ) / ↑(k + p))) *
          ((∏ j ∈ poles, (k + j) : ℤ) : ℚ) := by
        rw [cleared, eval_finsetSum, Int.cast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p hp
        rw [eval_mul, eval_prod]
        simp only [eval_add, eval_X, eval_C]
        rw [← Finset.prod_erase_mul poles (fun j => k + j) hp]
        have nonzero : ((k + p : ℤ) : ℚ) ≠ 0 := by exact_mod_cast gap.regular k hk p hp
        simp only [Int.cast_mul]
        field_simp
      _ = 0 := by rw [gap.vanishes k hk, zero_mul]
  · apply lt_of_le_of_lt _ gap.length
    apply natDegree_sum_le_of_forall_le
    intro p hp
    apply le_trans natDegree_mul_le
    apply Nat.add_le_add (gap.degree p hp)
    apply le_trans (natDegree_prod_le _ _)
    simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_erase_le

/-- The value of the numerator at every pole vanishes, even with many
terms sharing a denominator (these terms have already been added). -/
theorem Gap.pole_zero {poles samples : Finset ℤ} {piece : ℤ → ℤ[X]} {d : ℕ}
    (gap : Gap poles samples piece d) (p : ℤ) (hp : p ∈ poles) :
    (piece p).eval (-p) = 0 := by
  have equation := congrArg (eval (-p)) (cleared_zero gap)
  rw [cleared, eval_finsetSum, eval_zero, Finset.sum_eq_single_of_mem p hp] at equation
  · simp only [eval_mul, eval_prod, eval_add, eval_X, eval_C] at equation
    apply (mul_eq_zero.mp equation).resolve_right
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have := (Finset.mem_erase.mp hj).1
    omega
  · intro other _ different
    simp only [eval_mul, eval_prod, eval_add, eval_X, eval_C]
    have keep : p ∈ poles.erase other := Finset.mem_erase.mpr ⟨Ne.symm different, hp⟩
    rw [Finset.prod_eq_zero keep (by simp), mul_zero]

/-- A nonzero integer root must divide the first nonzero coefficient. -/
theorem large_root (poly : ℤ[X]) (root : ℤ)
    (small : ∀ i, |poly.coeff i| < |root|) (zero : poly.eval root = 0) : poly = 0 := by
  have nonzero : root ≠ 0 := by
    have pos := lt_of_le_of_lt (abs_nonneg _) (small 0)
    exact abs_pos.mp pos
  ext n
  rw [coeff_zero]
  induction n using Nat.strong_induction_on with
  | ind n earlier =>
    obtain ⟨rest, factor⟩ := (X_pow_dvd_iff.mpr earlier)
    have constant : poly.coeff n = rest.coeff 0 := by
      rw [factor, coeff_X_pow_mul']
      simp
    have rootRest : rest.eval root = 0 := by
      have eqn := zero
      rw [factor, eval_mul, eval_pow, eval_X] at eqn
      exact (mul_eq_zero.mp eqn).resolve_left (pow_ne_zero _ nonzero)
    have divisible : root ∣ poly.coeff n := by
      refine ⟨-rest.divX.eval root, ?_⟩
      have remainder := congrArg (eval root) (divX_mul_X_add rest)
      rw [eval_add, eval_mul, eval_X, eval_C, rootRest] at remainder
      rw [constant]
      linarith
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divisible
    have bound := small n
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at bound
    exact_mod_cast bound

/-- The change at one pole is a translated integer polynomial. Two
vanishing gaps force the whole change to vanish when the translation
puts that pole outside the coefficient bound. -/
theorem jump_recovery {poles left right : Finset ℤ}
    {before after : ℤ → ℤ[X]} {d : ℕ}
    (gapLeft : Gap poles left before d) (gapRight : Gap poles right after d)
    (p : ℤ) (hp : p ∈ poles) (offset : ℤ) (jump : ℤ[X])
    (translate : ∀ k, (after p).eval k - (before p).eval k = jump.eval (k - offset))
    (small : ∀ i, |jump.coeff i| < |(-p) - offset|) :
    jump = 0 := by
  apply large_root jump _ small
  rw [← translate, gapLeft.pole_zero p hp, gapRight.pole_zero p hp, sub_self]

end Sidep.Bonsai
