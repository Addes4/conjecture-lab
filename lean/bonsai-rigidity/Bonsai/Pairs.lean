module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact near pairs in the grafting and integral model.
The probability interpretation of the integral is in the manuscript. -/

@[expose] public section
noncomputable section
namespace Sidep.Bonsai
open MeasureTheory

/-- Syntax for the empty forest, grafting a new root, and disjoint union. -/
inductive Forest where
  | empty
  | root (children : Forest)
  | join (first second : Forest)

open Forest

def order : Forest → ℕ
  | empty => 0
  | root children => 1 + order children
  | join first second => order first + order second

def cluster (x y : ℝ) : Forest → ℝ
  | empty => 1
  | root children => 1 - y + x * y * cluster x y children
  | join first second => cluster x y first * cluster x y second

/-- The centered mark divided by y, written without a singularity at zero. -/
def mark (x y : ℝ) : Forest → ℝ
  | empty => 0
  | root children => x * cluster x y children - 1 + y * mark x y children
  | join first second => mark x y first + mark x y second

def centered (forest : Forest) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, mark x y forest

def expectation (forest : Forest) (x : ℝ) := centered forest x - centered forest 0

def graftSwap (first second : Forest) := root (join first (root second))

def pair : ℕ → Forest × Forest
  | 0 => (root (root empty), join (root empty) (root empty))
  | j + 1 =>
    let previous := pair j
    (graftSwap previous.1 previous.2, graftSwap previous.2 previous.1)

theorem pair_order (j : ℕ) :
    order (pair j).1 + 2 = 2 ^ (j + 2) ∧ order (pair j).2 + 2 = 2 ^ (j + 2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    simp only [pair, graftSwap, order, pow_succ _ (j + 2)]
    omega

def deltaP (j : ℕ) (x y : ℝ) := cluster x y (pair j).1 - cluster x y (pair j).2
def deltaQ (j : ℕ) (x y : ℝ) := mark x y (pair j).1 - mark x y (pair j).2
def weight (y : ℝ) := y * (1 - y)

theorem step_cluster (j : ℕ) (x y : ℝ) :
    deltaP (j + 1) x y = x * weight y * deltaP j x y := by
  simp only [deltaP, pair, graftSwap, cluster, weight]
  ring

theorem step_mark (j : ℕ) (x y : ℝ) :
    deltaQ (j + 1) x y = x * (1 - 2*y) * deltaP j x y + weight y * deltaQ j x y := by
  simp only [deltaQ, deltaP, pair, graftSwap, mark, cluster, weight]
  ring

theorem reflection (j : ℕ) (x y : ℝ) :
    deltaP j x (1-y) = deltaP j x y ∧
    deltaQ j x y + deltaQ j x (1-y) = (x-1)^2 * weight y ^ j := by
  induction j with
  | zero =>
    simp only [deltaP, deltaQ, pair, mark, cluster, pow_zero]
    constructor <;> ring
  | succ j ih =>
    have symmetry : weight (1-y) = weight y := by unfold weight; ring
    constructor
    · rw [step_cluster, step_cluster, symmetry, ih.1]
    · rw [step_mark, step_mark, symmetry, ih.1, pow_succ]
      calc
        _ = (deltaQ j x y + deltaQ j x (1-y)) * weight y := by ring
        _ = _ := by rw [ih.2]; ring

private theorem continuous_marks (forest : Forest) (x : ℝ) :
    Continuous (fun y => cluster x y forest) ∧ Continuous (fun y => mark x y forest) := by
  induction forest with
  | empty => simp only [mark, cluster]; exact ⟨continuous_const, continuous_const⟩
  | root children ih =>
    exact ⟨(continuous_const.sub continuous_id).add
      ((continuous_const.mul continuous_id).mul ih.1),
      ((continuous_const.mul ih.1).sub continuous_const).add (continuous_id.mul ih.2)⟩
  | join first second left right =>
    exact ⟨left.1.mul right.1, left.2.add right.2⟩

private theorem continuous_weight : Continuous weight :=
  continuous_id.mul (continuous_const.sub continuous_id)

def betaMoment (j : ℕ) : ℝ := ∫ y in (0 : ℝ)..1, weight y ^ j

private theorem moment_derivative (j : ℕ) (y : ℝ) :
    HasDerivAt (fun u => (2*u-1) * weight u ^ (j+1))
      ((4*(j:ℝ)+6) * weight y ^ (j+1) - ((j:ℝ)+1) * weight y ^ j) y := by
  have linear := ((hasDerivAt_id' y).const_mul 2).sub_const 1
  have quad : HasDerivAt weight ((1-y)+y*(-1)) y := by
    convert (hasDerivAt_id' y).mul ((hasDerivAt_id' y).const_sub 1) using 1
    · rfl
    · ring
  convert linear.mul (quad.pow (j+1)) using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply,
    weight, pow_succ]
  ring

theorem beta_recurrence (j : ℕ) :
    (4*(j:ℝ)+6) * betaMoment (j+1) = ((j:ℝ)+1) * betaMoment j := by
  have smooth (i : ℕ) (c : ℝ) : Continuous (fun y => c * weight y ^ i) :=
    continuous_const.mul (continuous_weight.pow i)
  have identity := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (f := fun u => (2*u-1) * weight u ^ (j+1))
    (f' := fun y => (4*(j:ℝ)+6) * weight y ^ (j+1) - ((j:ℝ)+1) * weight y ^ j)
    (fun y _ => moment_derivative j y)
    (((smooth (j+1) _).sub (smooth j _)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub ((smooth (j+1) _).intervalIntegrable _ _)
        ((smooth j _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at identity
  have endpoints : weight 1 = 0 ∧ weight 0 = 0 := by simp [weight]
  apply sub_eq_zero.mp
  simpa [betaMoment, endpoints.1, endpoints.2] using identity

theorem beta_formula (j : ℕ) :
    betaMoment j = (j.factorial : ℝ)^2 / ((2*j+1).factorial : ℝ) := by
  induction j with
  | zero => simp [betaMoment, intervalIntegral.integral_const]
  | succ j ih =>
    have recurrence := beta_recurrence j
    rw [ih] at recurrence
    rw [show 2*(j+1)+1 = (2*j+1)+1+1 by omega, Nat.factorial_succ j,
        Nat.factorial_succ (2*j+1+1), Nat.factorial_succ (2*j+1)]
    push_cast
    have nonzero : 0 < ((2*j+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    field_simp at recurrence ⊢
    nlinarith [congrArg (fun r : ℝ => ((j:ℝ)+1) * r) recurrence]

theorem centered_difference (j : ℕ) (x : ℝ) :
    centered (pair j).1 x - centered (pair j).2 x = (x-1)^2 * betaMoment j / 2 := by
  have continuous : Continuous (deltaQ j x) :=
    (continuous_marks _ x).2.sub (continuous_marks _ x).2
  have reflected : Continuous (fun y => deltaQ j x (1-y)) :=
    continuous.comp (continuous_const.sub continuous_id)
  have integral :
      (∫ y in (0 : ℝ)..1, deltaQ j x y + deltaQ j x (1-y)) = (x-1)^2 * betaMoment j := by
    simp_rw [(reflection j x _).2]
    rw [intervalIntegral.integral_const_mul, betaMoment]
  rw [intervalIntegral.integral_add (continuous.intervalIntegrable _ _)
      (reflected.intervalIntegrable _ _), intervalIntegral.integral_comp_sub_left,
      sub_self, sub_zero] at integral
  unfold centered
  rw [← intervalIntegral.integral_sub ((continuous_marks _ x).2.intervalIntegrable _ _)
      ((continuous_marks _ x).2.intervalIntegrable _ _)]
  change (∫ y in (0 : ℝ)..1, deltaQ j x y) = _
  linarith

/-- For every positive j both expressions are trees. Their integrated
invariants differ at orders one and two only. -/
theorem pair_difference (j : ℕ) (x : ℝ) :
    expectation (pair j).1 x - expectation (pair j).2 x =
    ((j.factorial : ℝ)^2 / (2 * ((2*j+1).factorial : ℝ))) * (x^2 - 2*x) := by
  unfold expectation
  rw [sub_sub_sub_comm, centered_difference, centered_difference, beta_formula]
  ring

theorem pair_distinct (j : ℕ) :
    expectation (pair j).1 1 ≠ expectation (pair j).2 1 := by
  apply sub_ne_zero.mp
  rw [pair_difference]
  have num : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have den : 0 < ((2*j+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  exact mul_ne_zero (by positivity) (by norm_num)

end Sidep.Bonsai
