module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.NumberTheory.Chebyshev

/-!
# The prime balance Euler factors

The entry cost at `p` is `p - 1` and each copy costs `costStep q p`. We use
the real variable `s` of the exponential tilt. The series calculus and the
saddle work for any integer base `q > 1` without estimates for prime density.
The final quantitative moment bounds use Chebyshev's inequalities.
-/

@[expose] public section

namespace Sidep.PrimeBalance

open Filter Set
open scoped Topology ContDiff

noncomputable section

def costStep (q p : ℕ) : ℝ :=
  Real.log ((p : ℝ) / q) / Real.log q

def weight (q p : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-(s * ((p : ℝ) - 1))) / (Real.exp (s * costStep q p) - 1)

def logProduct (q : ℕ) (s : ℝ) : ℝ :=
  ∑' p : ℕ, if q < p ∧ p.Prime then Real.log (1 + weight q p s) else 0

/-- The probability of paying the entry cost at `p`. -/
def activity (q p : ℕ) (s : ℝ) : ℝ :=
  weight q p s / (1 + weight q p s)

/-- Conditional mean cost of the copies after the first. -/
def meanExcess (q p : ℕ) (s : ℝ) : ℝ :=
  costStep q p / (Real.exp (s * costStep q p) - 1)

def activeMean (q p : ℕ) (s : ℝ) : ℝ :=
  (p : ℝ) - 1 + costStep q p + meanExcess q p s

def activeVariance (q p : ℕ) (s : ℝ) : ℝ :=
  meanExcess q p s * (costStep q p + meanExcess q p s)

def localMean (q p : ℕ) (s : ℝ) : ℝ :=
  activity q p s * activeMean q p s

/-- The two terms are the conditional variance and the variance due to entry. -/
def localVariance (q p : ℕ) (s : ℝ) : ℝ :=
  activity q p s * (activeVariance q p s + (1 - activity q p s) * activeMean q p s ^ 2)

def meanCost (q : ℕ) (s : ℝ) : ℝ :=
  ∑' p : ℕ, if q < p ∧ p.Prime then localMean q p s else 0

def varianceCost (q : ℕ) (s : ℝ) : ℝ :=
  ∑' p : ℕ, if q < p ∧ p.Prime then localVariance q p s else 0

variable {q p : ℕ} {s t : ℝ}

/-! ## Positivity and elementary bounds -/

theorem costStep_pos (hq : 1 < q) (hp : q < p) : 0 < costStep q p := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hp' : (q : ℝ) < p := by exact_mod_cast hp
  exact div_pos (Real.log_pos ((one_lt_div (by linarith : (0 : ℝ) < q)).2 hp'))
    (Real.log_pos hq')

theorem costStep_lower (hq : 1 < q) (hp : q < p) : costStep q (q + 1) ≤ costStep q p := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hp' : ((q + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hp' (by positivity)))
    (Real.log_pos hq').le

theorem costStep_le (hq : 1 < q) (p : ℕ) : costStep q p ≤ (p : ℝ) / Real.log q := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  exact div_le_div_of_nonneg_right
    ((Real.log_le_self (by positivity)).trans (div_le_self (by positivity) hq'.le))
    (Real.log_pos hq').le

private theorem entry_pos (hq : 1 < q) (hp : q < p) : 0 < (p : ℝ) - 1 :=
  sub_pos.mpr (by exact_mod_cast hq.trans hp)

theorem weight_den_pos (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    0 < Real.exp (s * costStep q p) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hs (costStep_pos hq hp)))

theorem weight_pos (hq : 1 < q) (hp : q < p) (hs : 0 < s) : 0 < weight q p s :=
  div_pos (Real.exp_pos _) (weight_den_pos hq hp hs)

theorem activity_pos (hq : 1 < q) (hp : q < p) (hs : 0 < s) : 0 < activity q p s :=
  div_pos (weight_pos hq hp hs) (add_pos one_pos (weight_pos hq hp hs))

theorem activity_lt_one (hq : 1 < q) (hp : q < p) (hs : 0 < s) : activity q p s < 1 :=
  (div_lt_one (add_pos one_pos (weight_pos hq hp hs))).2 (lt_add_of_pos_left _ one_pos)

theorem activity_le_weight (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    activity q p s ≤ weight q p s :=
  div_le_self (weight_pos hq hp hs).le (le_add_of_nonneg_right (weight_pos hq hp hs).le)

theorem meanExcess_pos (hq : 1 < q) (hp : q < p) (hs : 0 < s) : 0 < meanExcess q p s :=
  div_pos (costStep_pos hq hp) (weight_den_pos hq hp hs)

theorem meanExcess_le (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    meanExcess q p s ≤ 1 / s := by
  rw [meanExcess, div_le_div_iff₀ (weight_den_pos hq hp hs) hs, one_mul, mul_comm]
  exact le_sub_iff_add_le.mpr (Real.add_one_le_exp _)

theorem activeMean_pos (hq : 1 < q) (hp : q < p) (hs : 0 < s) : 0 < activeMean q p s :=
  add_pos (add_pos (entry_pos hq hp) (costStep_pos hq hp)) (meanExcess_pos hq hp hs)

theorem activeVariance_pos (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    0 < activeVariance q p s :=
  mul_pos (meanExcess_pos hq hp hs) (add_pos (costStep_pos hq hp) (meanExcess_pos hq hp hs))

private theorem one_sub_exp_neg (u : ℝ) :
    1 - Real.exp (-u) = (Real.exp u - 1) / Real.exp u := by
  rw [Real.exp_neg, sub_div, div_self (Real.exp_pos _).ne', one_div]

private theorem activeStep_eq (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    costStep q p + meanExcess q p s =
      costStep q p * Real.exp (s * costStep q p) / (Real.exp (s * costStep q p) - 1) := by
  have hd := (weight_den_pos hq hp hs).ne'
  rw [eq_div_iff hd, add_mul, meanExcess, div_mul_cancel₀ _ hd]
  ring

theorem activeMean_eq (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    activeMean q p s = (p : ℝ) - 1 + costStep q p / (1 - Real.exp (-(s * costStep q p))) := by
  rw [activeMean, add_assoc, activeStep_eq hq hp hs, one_sub_exp_neg, div_div_eq_mul_div]

theorem activeVariance_eq (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    activeVariance q p s = costStep q p ^ 2 * Real.exp (-(s * costStep q p)) /
      (1 - Real.exp (-(s * costStep q p))) ^ 2 := by
  rw [activeVariance, activeStep_eq hq hp hs, meanExcess, one_sub_exp_neg, Real.exp_neg,
    div_pow, div_div_eq_mul_div, div_mul_div_comm, ← pow_two, pow_two (Real.exp _),
    mul_assoc (costStep q p ^ 2), inv_mul_cancel_left₀ (Real.exp_ne_zero _)]
  ring

theorem localMean_pos (hq : 1 < q) (hp : q < p) (hs : 0 < s) : 0 < localMean q p s :=
  mul_pos (activity_pos hq hp hs) (activeMean_pos hq hp hs)

theorem localVariance_pos (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    0 < localVariance q p s :=
  mul_pos (activity_pos hq hp hs) (add_pos_of_pos_of_nonneg (activeVariance_pos hq hp hs)
    (mul_nonneg (sub_pos.mpr (activity_lt_one hq hp hs)).le (sq_nonneg _)))

/-- A single exponential envelope on the whole half-line `s ≥ t > 0`. -/
theorem weight_le_exp (hq : 1 < q) (hp : q < p) (ht : 0 < t) (hts : t ≤ s) :
    weight q p s ≤ Real.exp t / (t * costStep q (q + 1)) * Real.exp (-t * p) := by
  have lower : t * costStep q (q + 1) ≤ Real.exp (s * costStep q p) - 1 := by
    refine le_trans (mul_le_mul hts (costStep_lower hq hp) (costStep_pos hq (by omega)).le
      (ht.trans_le hts).le) ?_
    exact le_sub_iff_add_le.mpr (Real.add_one_le_exp _)
  rw [weight, div_mul_eq_mul_div, ← Real.exp_add]
  refine div_le_div₀ (Real.exp_pos _).le (Real.exp_monotone ?_)
    (mul_pos ht (costStep_pos hq (by omega))) lower
  linarith only [mul_le_mul_of_nonneg_right hts (entry_pos hq hp).le]

/-! ## Local calculus -/

private theorem hasDerivAt_den (q p : ℕ) (s : ℝ) :
    HasDerivAt (fun x => Real.exp (x * costStep q p) - 1)
      (Real.exp (s * costStep q p) * costStep q p) s := by
  simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (costStep q p)).exp.sub_const 1

theorem hasDerivAt_meanExcess (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasDerivAt (meanExcess q p) (-activeVariance q p s) s := by
  have hd := (weight_den_pos hq hp hs).ne'
  refine ((hasDerivAt_const s (costStep q p)).div (hasDerivAt_den q p s) hd).congr_deriv ?_
  unfold activeVariance meanExcess
  field_simp
  ring

theorem hasDerivAt_activeMean (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasDerivAt (activeMean q p) (-activeVariance q p s) s :=
  (hasDerivAt_meanExcess hq hp hs).const_add _

theorem hasDerivAt_weight (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasDerivAt (weight q p) (-(weight q p s * activeMean q p s)) s := by
  have hd := (weight_den_pos hq hp hs).ne'
  have hn := ((hasDerivAt_id' s).mul_const ((p : ℝ) - 1)).neg.exp
  refine (hn.div (hasDerivAt_den q p s) hd).congr_deriv ?_
  simp only [Pi.neg_apply, weight, activeMean, meanExcess]
  field_simp
  ring

theorem hasDerivAt_log_weight (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasDerivAt (fun x => Real.log (1 + weight q p x)) (-localMean q p s) s := by
  have hd := (add_pos one_pos (weight_pos hq hp hs)).ne'
  refine (((hasDerivAt_weight hq hp hs).const_add 1).log hd).congr_deriv ?_
  unfold localMean activity
  ring

theorem hasDerivAt_activity (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasDerivAt (activity q p) (-(activity q p s * (1 - activity q p s) * activeMean q p s)) s := by
  have hd := (add_pos one_pos (weight_pos hq hp hs)).ne'
  have hw := hasDerivAt_weight hq hp hs
  refine (hw.div (hw.const_add 1) hd).congr_deriv ?_
  unfold activity
  field_simp
  ring

theorem hasDerivAt_localMean (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasDerivAt (localMean q p) (-localVariance q p s) s := by
  refine ((hasDerivAt_activity hq hp hs).fun_mul
    (hasDerivAt_activeMean hq hp hs)).congr_deriv ?_
  unfold localVariance
  ring

/-! ## Passing derivatives through sums

On a half-line, the mean value theorem gives the same envelope for the
difference quotients as for the derivatives. The uniform limit theorem then
applies on the punctured neighborhood of any interior point.
-/

private def HasEnvelope (F : ℕ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ u : ℕ → ℝ, Summable u ∧ ∀ n x, t ≤ x → ‖F n x‖ ≤ u n

variable {F G : ℕ → ℝ → ℝ}

private theorem HasEnvelope.summable (hF : HasEnvelope F t) (hts : t ≤ s) :
    Summable (fun n => F n s) := by
  obtain ⟨u, hu, hb⟩ := hF
  exact hu.of_norm_bounded fun n => hb n s hts

private theorem HasEnvelope.neg (hF : HasEnvelope F t) : HasEnvelope (fun n x => -F n x) t := by
  obtain ⟨u, hu, hb⟩ := hF
  exact ⟨u, hu, fun n x hx => by simpa only [norm_neg] using hb n x hx⟩

private theorem HasEnvelope.tendsto_tsum (hF : HasEnvelope F t) {l : Filter ℝ} (hl : Ici t ∈ l)
    {a : ℕ → ℝ} (ha : Summable a) (h : ∀ n, Tendsto (F n) l (𝓝 (a n))) :
    Tendsto (fun x => ∑' n, F n x) l (𝓝 (∑' n, a n)) := by
  obtain ⟨u, hu, hb⟩ := hF
  have hU := tendstoUniformlyOn_tsum (f := F) (s := Ici t) hu hb
  have hUl := hU.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr hl)
  exact hUl.tendsto_of_eventually_tendsto (L := fun T : Finset ℕ => ∑ n ∈ T, a n)
    (Eventually.of_forall fun T => tendsto_finsetSum T fun n _ => h n) ha.hasSum

private theorem hasDerivAt_series (hF : ∀ x, t ≤ x → Summable (fun n => F n x))
    (hG : HasEnvelope G t) (hd : ∀ n x, t ≤ x → HasDerivAt (F n) (G n x) x) (hts : t < s) :
    HasDerivAt (fun x => ∑' n, F n x) (∑' n, G n s) s := by
  have slopes : HasEnvelope (fun n => slope (F n) s) t := by
    obtain ⟨u, hu, hb⟩ := hG
    refine ⟨u, hu, fun n x hx => ?_⟩
    simp only [slope_def_field]
    by_cases h : x = s
    · rw [h, sub_self, zero_div, norm_zero]
      exact (norm_nonneg _).trans (hb n s hts.le)
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))]
    exact (convex_Ici t).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := G n)
      (fun y hy => (hd n y hy).hasDerivWithinAt) (hb n) hts.le hx
  have near : Ici t ∈ 𝓝[≠] s := nhdsWithin_le_nhds (Ici_mem_nhds hts)
  rw [hasDerivAt_iff_tendsto_slope]
  refine (slopes.tendsto_tsum near (hG.summable hts.le)
    (fun n => (hd n s hts.le).tendsto_slope)).congr' ?_
  filter_upwards [near] with x hx
  simp only [slope_def_field, tsum_div_const, (hF x hx).tsum_sub (hF s hts.le)]

/-! ## Moments of one prime exponent

The zero exponent has cost zero. For a positive exponent we index the
geometric law by the number of copies *after* the first, starting at zero.
All sums in this section are over exponents, for one fixed `p > q`.
-/

def primeExponentCost (q p j : ℕ) : ℝ :=
  if j = 0 then 0 else (p : ℝ) - 1 + costStep q p * j

def localMass (q p : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-(s * primeExponentCost q p j)) / (1 + weight q p s)

/-- Mass of exponent `j + 1` conditional on activity. -/
def activeMass (q p : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  (1 - Real.exp (-(s * costStep q p))) * Real.exp (-(s * costStep q p)) ^ j

@[simp] theorem primeExponentCost_zero (q p : ℕ) : primeExponentCost q p 0 = 0 := by
  simp [primeExponentCost]

@[simp] theorem primeExponentCost_succ (q p j : ℕ) :
    primeExponentCost q p (j + 1) = (p : ℝ) - 1 + costStep q p * ((j : ℝ) + 1) := by
  simp [primeExponentCost]

theorem primeExponentCost_lower (hq : 1 < q) (hp : q < p) (j : ℕ) :
    costStep q p * j ≤ primeExponentCost q p j := by
  by_cases hj : j = 0
  · simp [hj]
  rw [primeExponentCost, ite_eq_right hj]
  exact le_add_of_nonneg_left (entry_pos hq hp).le

theorem primeExponentCost_nonneg (hq : 1 < q) (hp : q < p) (j : ℕ) :
    0 ≤ primeExponentCost q p j :=
  (mul_nonneg (costStep_pos hq hp).le (Nat.cast_nonneg _)).trans (primeExponentCost_lower hq hp j)

theorem primeExponentCost_upper (hq : 1 < q) (hp : q < p) (j : ℕ) :
    primeExponentCost q p j ≤ ((p : ℝ) - 1 + costStep q p) * j := by
  by_cases hj : j = 0
  · simp [hj]
  rw [primeExponentCost, ite_eq_right hj, add_mul]
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  exact add_le_add (le_mul_of_one_le_right (entry_pos hq hp).le hj') le_rfl

theorem activeMass_pos (hq : 1 < q) (hp : q < p) (hs : 0 < s) (j : ℕ) :
    0 < activeMass q p s j :=
  mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
    (mul_pos hs (costStep_pos hq hp))))) (pow_pos (Real.exp_pos _) j)

theorem hasSum_activeMass (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasSum (activeMass q p s) 1 := by
  have hr := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hs (costStep_pos hq hp)))
  have h := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
    (1 - Real.exp (-(s * costStep q p)))
  rw [mul_inv_cancel₀ (sub_pos.mpr hr).ne'] at h
  exact h

theorem exp_primeExponentCost_succ (hq : 1 < q) (hp : q < p) (hs : 0 < s) (j : ℕ) :
    Real.exp (-(s * primeExponentCost q p (j + 1))) = weight q p s * activeMass q p s j := by
  have h : weight q p s * (1 - Real.exp (-(s * costStep q p))) =
      Real.exp (-(s * ((p : ℝ) - 1))) * Real.exp (-(s * costStep q p)) := by
    have hd := (weight_den_pos hq hp hs).ne'
    rw [weight, Real.exp_neg (s * costStep q p)]
    field_simp
  rw [activeMass, ← mul_assoc, h, primeExponentCost_succ, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem hasSum_weight (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasSum (fun j : ℕ => Real.exp (-(s * ((p : ℝ) - 1 + costStep q p * ((j : ℝ) + 1)))))
      (weight q p s) := by
  have h := (hasSum_activeMass hq hp hs).mul_left (weight q p s)
  rw [mul_one] at h
  refine h.congr_fun fun j => ?_
  rw [← exp_primeExponentCost_succ hq hp hs, primeExponentCost_succ]

theorem hasSum_primeExponentWeight (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasSum (fun j => Real.exp (-(s * primeExponentCost q p j))) (1 + weight q p s) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, primeExponentCost_zero, mul_zero, neg_zero, Real.exp_zero,
    add_sub_cancel_left, primeExponentCost_succ]
  exact hasSum_weight hq hp hs

theorem localMass_pos (hq : 1 < q) (hp : q < p) (hs : 0 < s) (j : ℕ) :
    0 < localMass q p s j :=
  div_pos (Real.exp_pos _) (add_pos one_pos (weight_pos hq hp hs))

theorem localMass_zero (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    localMass q p s 0 = 1 - activity q p s := by
  have hd := (add_pos one_pos (weight_pos hq hp hs)).ne'
  rw [localMass, primeExponentCost_zero, mul_zero, neg_zero, Real.exp_zero, activity]
  field_simp
  ring

theorem localMass_succ (hq : 1 < q) (hp : q < p) (hs : 0 < s) (j : ℕ) :
    localMass q p s (j + 1) = activity q p s * activeMass q p s j := by
  rw [localMass, exp_primeExponentCost_succ hq hp hs, activity, div_mul_eq_mul_div]

theorem hasSum_localMass (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasSum (localMass q p s) 1 := by
  have h := (hasSum_primeExponentWeight hq hp hs).div_const (1 + weight q p s)
  rw [div_self (add_pos one_pos (weight_pos hq hp hs)).ne'] at h
  exact h

theorem hasSum_localMass_succ (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasSum (fun j => localMass q p s (j + 1)) (activity q p s) := by
  have h := (hasSum_activeMass hq hp hs).mul_left (activity q p s)
  rw [mul_one] at h
  exact h.congr_fun (localMass_succ hq hp hs)

private def momentTerm (q p k j : ℕ) (s : ℝ) : ℝ :=
  primeExponentCost q p j ^ k * Real.exp (-(s * primeExponentCost q p j))

private theorem momentTerm_envelope (hq : 1 < q) (hp : q < p) (ht : 0 < t) (k : ℕ) :
    HasEnvelope (momentTerm q p k) t := by
  have ha := costStep_pos hq hp
  have hsum := Real.summable_pow_mul_exp_neg_nat_mul k (mul_pos ht ha)
  refine ⟨_, hsum.mul_left (((p : ℝ) - 1 + costStep q p) ^ k), fun j s hts => ?_⟩
  have hl := primeExponentCost_lower hq hp j
  have hc := primeExponentCost_nonneg hq hp j
  rw [momentTerm, Real.norm_of_nonneg (by positivity), ← mul_assoc, ← mul_pow]
  refine mul_le_mul (pow_le_pow_left₀ hc (primeExponentCost_upper hq hp j) k)
    (Real.exp_monotone ?_) (Real.exp_pos _).le
    (pow_nonneg (hc.trans (primeExponentCost_upper hq hp j)) k)
  rw [neg_mul, mul_assoc, neg_le_neg_iff]
  exact mul_le_mul hts hl (by positivity) (ht.trans_le hts).le

theorem summable_primeMoment (hq : 1 < q) (hp : q < p) (hs : 0 < s) (k : ℕ) :
    Summable (fun j => primeExponentCost q p j ^ k * Real.exp (-(s * primeExponentCost q p j))) :=
  (momentTerm_envelope hq hp hs k).summable le_rfl

private theorem hasSum_next_moment (hq : 1 < q) (hp : q < p) (hs : 0 < s) (k : ℕ)
    {f : ℝ → ℝ} {m : ℝ} (hf : ∀ x, 0 < x → HasSum (fun j => momentTerm q p k j x) (f x))
    (hd : HasDerivAt f (-m) s) : HasSum (fun j => momentTerm q p (k + 1) j s) m := by
  have ht := half_pos hs
  have hterm (j : ℕ) (x : ℝ) (_ : s / 2 ≤ x) :
      HasDerivAt (momentTerm q p k j) (-momentTerm q p (k + 1) j x) x := by
    have h := ((hasDerivAt_id' x).mul_const (primeExponentCost q p j)).neg.exp
    refine (h.const_mul (primeExponentCost q p j ^ k)).congr_deriv ?_
    simp only [momentTerm, Pi.neg_apply, pow_succ]
    ring
  have h := hasDerivAt_series (F := momentTerm q p k)
    (fun _ hx => (hf _ (ht.trans_le hx)).summable)
    (momentTerm_envelope hq hp ht (k + 1)).neg hterm (half_lt_self hs)
  simp only [tsum_neg] at h
  have he : f =ᶠ[𝓝 s] fun x => ∑' j, momentTerm q p k j x := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact (hf x hx).tsum_eq.symm
  rw [← neg_injective ((h.congr_of_eventuallyEq he).unique hd)]
  exact ((momentTerm_envelope hq hp hs (k + 1)).summable le_rfl).hasSum

theorem hasSum_primeCostWeight (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasSum (fun j => primeExponentCost q p j * Real.exp (-(s * primeExponentCost q p j)))
      (weight q p s * activeMean q p s) := by
  have h := hasSum_next_moment hq hp hs 0 (f := fun x => 1 + weight q p x)
    (fun x hx => by
      simp only [momentTerm, pow_zero, one_mul]
      exact hasSum_primeExponentWeight hq hp hx)
    ((hasDerivAt_weight hq hp hs).const_add 1)
  simpa only [momentTerm, zero_add, pow_one] using h

theorem hasSum_sq_primeCostWeight (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasSum (fun j => primeExponentCost q p j ^ 2 * Real.exp (-(s * primeExponentCost q p j)))
      (weight q p s * (activeVariance q p s + activeMean q p s ^ 2)) := by
  refine hasSum_next_moment hq hp hs 1 (f := fun x => weight q p x * activeMean q p x)
    (fun x hx => ?_) ?_
  · simp only [momentTerm, pow_one]
    exact hasSum_primeCostWeight hq hp hx
  · refine ((hasDerivAt_weight hq hp hs).fun_mul
      (hasDerivAt_activeMean hq hp hs)).congr_deriv ?_
    ring

private theorem hasSum_active_of_weighted (hq : 1 < q) (hp : q < p) (hs : 0 < s)
    {f : ℕ → ℝ} {m : ℝ} (h0 : f 0 = 0)
    (h : HasSum (fun j => f j * Real.exp (-(s * primeExponentCost q p j))) (weight q p s * m)) :
    HasSum (fun j => f (j + 1) * activeMass q p s j) m := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0, zero_mul, sub_zero] at h
  have hw := (weight_pos hq hp hs).ne'
  have hm := h.div_const (weight q p s)
  rw [mul_div_cancel_left₀ _ hw] at hm
  refine hm.congr_fun fun j => ?_
  rw [exp_primeExponentCost_succ hq hp hs, mul_left_comm, mul_div_cancel_left₀ _ hw]

private theorem hasSum_centered_sq {f mass : ℕ → ℝ} {m v : ℝ}
    (h0 : HasSum mass 1) (h1 : HasSum (fun j => f j * mass j) m)
    (h2 : HasSum (fun j => f j ^ 2 * mass j) (v + m ^ 2)) :
    HasSum (fun j => (f j - m) ^ 2 * mass j) v := by
  have h := (h2.sub (h1.mul_left (2 * m))).add (h0.mul_left (m ^ 2))
  rw [show v + m ^ 2 - 2 * m * m + m ^ 2 * 1 = v by ring] at h
  exact h.congr_fun fun _ => by ring

theorem hasSum_activeMean (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasSum (fun j => primeExponentCost q p (j + 1) * activeMass q p s j) (activeMean q p s) :=
  hasSum_active_of_weighted hq hp hs (primeExponentCost_zero q p) (hasSum_primeCostWeight hq hp hs)

theorem hasSum_activeVariance (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasSum (fun j => (primeExponentCost q p (j + 1) - activeMean q p s) ^ 2 * activeMass q p s j)
      (activeVariance q p s) :=
  hasSum_centered_sq (f := fun j => primeExponentCost q p (j + 1)) (hasSum_activeMass hq hp hs)
    (hasSum_activeMean hq hp hs) (hasSum_active_of_weighted hq hp hs
      (f := fun j => primeExponentCost q p j ^ 2) (by simp) (hasSum_sq_primeCostWeight hq hp hs))

theorem hasSum_localMean (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasSum (fun j => primeExponentCost q p j * localMass q p s j) (localMean q p s) := by
  rw [localMean, activity, div_mul_eq_mul_div]
  exact ((hasSum_primeCostWeight hq hp hs).div_const _).congr_fun
    fun j => (mul_div_assoc _ _ _).symm

theorem hasSum_localVariance (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasSum (fun j => (primeExponentCost q p j - localMean q p s) ^ 2 * localMass q p s j)
      (localVariance q p s) := by
  refine hasSum_centered_sq (f := primeExponentCost q p) (hasSum_localMass hq hp hs)
    (hasSum_localMean hq hp hs) ?_
  have h : localVariance q p s + localMean q p s ^ 2 =
      activity q p s * (activeVariance q p s + activeMean q p s ^ 2) := by
    unfold localVariance localMean
    ring
  rw [h, activity, div_mul_eq_mul_div]
  exact ((hasSum_sq_primeCostWeight hq hp hs).div_const _).congr_fun
    fun j => (mul_div_assoc _ _ _).symm

/-! ## Convergence of the Euler product -/

private theorem envelope_of_weight_bound (hq : 1 < q) (ht : 0 < t) {C : ℝ} (hC : 0 ≤ C)
    (k : ℕ) (hb : ∀ p, q < p → ∀ s, t ≤ s → ‖F p s‖ ≤ weight q p s * (C * (p : ℝ) ^ k)) :
    HasEnvelope (fun p s => if q < p ∧ p.Prime then F p s else 0) t := by
  let A := Real.exp t / (t * costStep q (q + 1))
  have hA : 0 < A := div_pos (Real.exp_pos _) (mul_pos ht (costStep_pos hq (by omega)))
  refine ⟨_, (Real.summable_pow_mul_exp_neg_nat_mul k ht).mul_left (A * C), fun p s hts => ?_⟩
  dsimp only
  split
  · next h =>
    refine (hb p h.1 s hts).trans ?_
    calc
      _ ≤ A * Real.exp (-t * p) * (C * (p : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right (weight_le_exp hq h.1 ht hts) (by positivity)
      _ = _ := by ring
  · rw [norm_zero]
    positivity

theorem summable_weight_mul_pow (hq : 1 < q) (hs : 0 < s) (k : ℕ) :
    Summable (fun p : ℕ => if q < p ∧ p.Prime then weight q p s * (p : ℝ) ^ k else 0) := by
  refine (envelope_of_weight_bound (F := fun p x => weight q p x * (p : ℝ) ^ k)
    hq hs zero_le_one k ?_).summable le_rfl
  intro p hp x hx
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg (weight_pos hq hp (hs.trans_le hx)).le
    (by positivity))]

theorem summable_weight (hq : 1 < q) (hs : 0 < s) :
    Summable (fun p : ℕ => if q < p ∧ p.Prime then weight q p s else 0) := by
  simpa only [pow_zero, mul_one] using summable_weight_mul_pow hq hs 0

theorem summable_activity (hq : 1 < q) (hs : 0 < s) :
    Summable (fun p : ℕ => if q < p ∧ p.Prime then activity q p s else 0) := by
  apply (summable_weight hq hs).of_nonneg_of_le
  · intro p
    split
    · next h => exact (activity_pos hq h.1 hs).le
    · exact le_rfl
  · intro p
    split
    · next h => exact activity_le_weight hq h.1 hs
    · exact le_rfl

/-- The summand of `logProduct`, including the restriction to primes above `q`. -/
def primeLog (q p : ℕ) (s : ℝ) : ℝ :=
  if q < p ∧ p.Prime then Real.log (1 + weight q p s) else 0

private theorem primeLog_envelope (hq : 1 < q) (ht : 0 < t) : HasEnvelope (primeLog q) t := by
  refine envelope_of_weight_bound (F := fun p x => Real.log (1 + weight q p x))
    hq ht zero_le_one 0 ?_
  intro p hp s hts
  have hw := weight_pos hq hp (ht.trans_le hts)
  rw [pow_zero, mul_one, mul_one, Real.norm_of_nonneg
    (Real.log_nonneg (le_add_of_nonneg_right hw.le))]
  simpa using Real.log_le_sub_one_of_pos (add_pos one_pos hw)

theorem summable_logProduct (hq : 1 < q) (hs : 0 < s) :
    Summable (fun p : ℕ => if q < p ∧ p.Prime then Real.log (1 + weight q p s) else 0) :=
  (primeLog_envelope hq hs).summable le_rfl

theorem hasProd_weight (hq : 1 < q) (hs : 0 < s) :
    HasProd (fun p : ℕ => if q < p ∧ p.Prime then 1 + weight q p s else 1)
      (Real.exp (logProduct q s)) := by
  refine (summable_logProduct hq hs).hasSum.rexp.congr_fun fun p => ?_
  rw [Function.comp_apply]
  split
  · next h => exact (Real.exp_log (add_pos one_pos (weight_pos hq h.1 hs))).symm
  · exact Real.exp_zero.symm

theorem hasProd_primeExponentWeight (hq : 1 < q) (hs : 0 < s) :
    HasProd (fun p : ℕ => if q < p ∧ p.Prime then
      ∑' j, Real.exp (-(s * primeExponentCost q p j)) else 1) (Real.exp (logProduct q s)) := by
  refine (hasProd_weight hq hs).congr_fun fun p => ?_
  split
  · next h => exact (hasSum_primeExponentWeight hq h.1 hs).tsum_eq
  · rfl

/-! ## Polynomial factors in all higher derivatives

Every positive-order derivative of the log factor contains `activity`
times a polynomial in `p - 1`, `costStep`, `meanExcess` and `activity`.
These generators are closed under differentiation and, on `s ≥ t > 0`,
are bounded by constants or linear functions of `p`. The extra `activity`
retains the exponential decay, regardless of the order of differentiation.
-/

private inductive Coeff (q : ℕ) : (ℕ → ℝ → ℝ) → Prop
  | const (c : ℝ) : Coeff q (fun _ _ => c)
  | entry : Coeff q (fun p _ => (p : ℝ) - 1)
  | step : Coeff q (fun p _ => costStep q p)
  | excess : Coeff q (meanExcess q)
  | prob : Coeff q (activity q)
  | neg {f} : Coeff q f → Coeff q (fun p s => -f p s)
  | add {f g} : Coeff q f → Coeff q g → Coeff q (fun p s => f p s + g p s)
  | mul {f g} : Coeff q f → Coeff q g → Coeff q (fun p s => f p s * g p s)

private theorem Coeff.inactive : Coeff q (fun p s => 1 - activity q p s) := by
  simp only [sub_eq_add_neg]
  exact .add (.const 1) (.neg .prob)

private theorem Coeff.mean : Coeff q (activeMean q) :=
  .add (.add .entry .step) .excess

private theorem Coeff.variance : Coeff q (activeVariance q) :=
  .mul .excess (.add .step .excess)

private theorem Coeff.differentiate (hF : Coeff q F) (hq : 1 < q) :
    ∃ G, Coeff q G ∧ ∀ p, q < p → ∀ x, 0 < x → HasDerivAt (F p) (G p x) x := by
  induction hF with
  | const c => exact ⟨_, .const 0, fun _ _ x _ => hasDerivAt_const x c⟩
  | entry => exact ⟨_, .const 0, fun _ _ x _ => hasDerivAt_const x _⟩
  | step => exact ⟨_, .const 0, fun _ _ x _ => hasDerivAt_const x _⟩
  | excess => exact ⟨_, .neg .variance, fun _ hp _ hs => hasDerivAt_meanExcess hq hp hs⟩
  | prob =>
    exact ⟨_, .neg (.mul (.mul .prob .inactive) .mean),
      fun _ hp _ hs => hasDerivAt_activity hq hp hs⟩
  | neg _ ih =>
    obtain ⟨_, hg, hd⟩ := ih
    exact ⟨_, .neg hg, fun p hp x hx => (hd p hp x hx).neg⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨_, hf, df⟩ := ih₁
    obtain ⟨_, hg, dg⟩ := ih₂
    exact ⟨_, .add hf hg, fun p hp x hx => (df p hp x hx).add (dg p hp x hx)⟩
  | mul hf hg ih₁ ih₂ =>
    obtain ⟨_, hf', df⟩ := ih₁
    obtain ⟨_, hg', dg⟩ := ih₂
    exact ⟨_, .add (.mul hf' hg) (.mul hf hg'),
      fun p hp x hx => (df p hp x hx).fun_mul (dg p hp x hx)⟩

private theorem Coeff.bound (hF : Coeff q F) (hq : 1 < q) (ht : 0 < t) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ p, q < p → ∀ s, t ≤ s → ‖F p s‖ ≤ C * (p : ℝ) ^ k := by
  induction hF with
  | const c => exact ⟨‖c‖, 0, norm_nonneg _, by simp⟩
  | entry =>
    refine ⟨1, 1, zero_le_one, fun p hp _ _ => ?_⟩
    simp only [Real.norm_of_nonneg (entry_pos hq hp).le, pow_one, one_mul]
    exact sub_le_self _ zero_le_one
  | step =>
    have hl : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
    refine ⟨(Real.log q)⁻¹, 1, (inv_pos.mpr hl).le, fun p hp _ _ => ?_⟩
    simpa only [Real.norm_of_nonneg (costStep_pos hq hp).le, pow_one, div_eq_inv_mul] using
      costStep_le hq p
  | excess =>
    refine ⟨1 / t, 0, by positivity, fun p hp s hts => ?_⟩
    have hs := ht.trans_le hts
    simp only [Real.norm_of_nonneg (meanExcess_pos hq hp hs).le, pow_zero, mul_one]
    exact (meanExcess_le hq hp hs).trans (one_div_le_one_div_of_le ht hts)
  | prob =>
    refine ⟨1, 0, zero_le_one, fun p hp s hts => ?_⟩
    have hs := ht.trans_le hts
    simpa only [Real.norm_of_nonneg (activity_pos hq hp hs).le, pow_zero, mul_one] using
      (activity_lt_one hq hp hs).le
  | neg _ ih =>
    obtain ⟨C, k, hC, hb⟩ := ih
    exact ⟨C, k, hC, fun p hp s hts => by simpa only [norm_neg] using hb p hp s hts⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨C, k, hC, hb⟩ := ih₁
    obtain ⟨D, l, hD, hc⟩ := ih₂
    refine ⟨C + D, k + l, add_nonneg hC hD, fun p hp s hts => ?_⟩
    have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast (hq.trans hp).le
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((hb p hp s hts).trans ?_)
      ((hc p hp s hts).trans ?_))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp' (Nat.le_add_right _ _)) hC
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp' (Nat.le_add_left _ _)) hD
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨C, k, hC, hb⟩ := ih₁
    obtain ⟨D, l, hD, hc⟩ := ih₂
    refine ⟨C * D, k + l, mul_nonneg hC hD, fun p hp s hts => ?_⟩
    simp only [norm_mul, pow_add]
    rw [mul_mul_mul_comm C D]
    exact mul_le_mul (hb p hp s hts) (hc p hp s hts) (norm_nonneg _) (by positivity)

private def ActivityTerm (q : ℕ) (F : ℕ → ℝ → ℝ) : Prop :=
  ∃ f, Coeff q f ∧ ∀ p s, 0 < s →
    F p s = if q < p ∧ p.Prime then activity q p s * f p s else 0

private theorem ActivityTerm.envelope (hF : ActivityTerm q F) (hq : 1 < q) (ht : 0 < t) :
    HasEnvelope F t := by
  obtain ⟨f, hf, heq⟩ := hF
  obtain ⟨C, k, hC, hb⟩ := hf.bound hq ht
  have h := envelope_of_weight_bound (F := fun p s => activity q p s * f p s) hq ht hC k
    (fun p hp s hts => by
      have hs := ht.trans_le hts
      rw [norm_mul, Real.norm_of_nonneg (activity_pos hq hp hs).le]
      exact mul_le_mul (activity_le_weight hq hp hs) (hb p hp s hts) (norm_nonneg _)
        (weight_pos hq hp hs).le)
  obtain ⟨u, hu, hu'⟩ := h
  refine ⟨u, hu, fun p s hts => ?_⟩
  rw [heq p s (ht.trans_le hts)]
  exact hu' p s hts

private theorem ActivityTerm.differentiate (hF : ActivityTerm q F) (hq : 1 < q) :
    ActivityTerm q (fun p => deriv (F p)) ∧ ∀ p s, 0 < s → DifferentiableAt ℝ (F p) s := by
  obtain ⟨f, hf, heq⟩ := hF
  obtain ⟨g, hg, hd⟩ := hf.differentiate hq
  let H := fun p s => -((1 - activity q p s) * activeMean q p s * f p s) + g p s
  have hH : Coeff q H := .add (.neg (.mul (.mul .inactive .mean) hf)) hg
  have h (p : ℕ) (s : ℝ) (hs : 0 < s) : HasDerivAt (F p)
      (if q < p ∧ p.Prime then activity q p s * H p s else 0) s := by
    split
    · next hp =>
      have hprod := (hasDerivAt_activity hq hp.1 hs).fun_mul (hd p hp.1 s hs)
      refine (hprod.congr_deriv ?_).congr_of_eventuallyEq ?_
      · dsimp [H]
        ring
      · filter_upwards [Ioi_mem_nhds hs] with x hx
        exact (heq p x hx).trans (ite_eq_left hp)
    · next hp =>
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs] with x hx
      exact (heq p x hx).trans (ite_eq_right hp)
  exact ⟨⟨H, hH, fun p s hs => (h p s hs).deriv⟩, fun p s hs => (h p s hs).differentiableAt⟩

private theorem mean_envelope (hq : 1 < q) (ht : 0 < t) :
    HasEnvelope (fun p s => if q < p ∧ p.Prime then localMean q p s else 0) t :=
  ActivityTerm.envelope ⟨_, .mean, fun _ _ _ => rfl⟩ hq ht

theorem summable_localMean (hq : 1 < q) (hs : 0 < s) :
    Summable (fun p : ℕ => if q < p ∧ p.Prime then localMean q p s else 0) :=
  (mean_envelope hq hs).summable le_rfl

theorem summable_localVariance (hq : 1 < q) (hs : 0 < s) :
    Summable (fun p : ℕ => if q < p ∧ p.Prime then localVariance q p s else 0) := by
  have hc : Coeff q (fun p x => activeMean q p x ^ 2) := by
    simp only [pow_two]
    exact .mul .mean .mean
  have h : ActivityTerm q (fun p x => if q < p ∧ p.Prime then localVariance q p x else 0) :=
    ⟨_, .add .variance (.mul .inactive hc), fun _ _ _ => rfl⟩
  exact (h.envelope hq hs).summable le_rfl

/-! ## Termwise differentiation of the full prime sum -/

theorem hasDerivAt_primeLog (hq : 1 < q) (p : ℕ) (hs : 0 < s) :
    HasDerivAt (primeLog q p) (-(if q < p ∧ p.Prime then localMean q p s else 0)) s := by
  unfold primeLog
  by_cases hp : q < p ∧ p.Prime
  · simp only [ite_eq_left hp]
    exact hasDerivAt_log_weight hq hp.1 hs
  · simp only [ite_eq_right hp, neg_zero]
    exact hasDerivAt_const s _

theorem hasDerivAt_deriv_primeLog (hq : 1 < q) (p : ℕ) (hs : 0 < s) :
    HasDerivAt (deriv (primeLog q p)) (if q < p ∧ p.Prime then localVariance q p s else 0) s := by
  split
  · next hp =>
    refine ((hasDerivAt_localMean hq hp.1 hs).neg.congr_deriv (neg_neg _)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with x hx
    simpa only [ite_eq_left hp, Pi.neg_apply] using (hasDerivAt_primeLog hq p hx).deriv
  · next hp =>
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with x hx
    simpa only [ite_eq_right hp, neg_zero] using (hasDerivAt_primeLog hq p hx).deriv

private theorem primeLog_succ (hq : 1 < q) (k : ℕ) :
    ActivityTerm q (fun p => iteratedDeriv (k + 1) (primeLog q p)) := by
  induction k with
  | zero =>
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    refine ⟨_, .neg .mean, fun p s hs => ?_⟩
    dsimp only
    rw [(hasDerivAt_primeLog hq p hs).deriv]
    split <;> simp [localMean]
  | succ k ih =>
    simp only [iteratedDeriv_succ] at ih ⊢
    exact (ih.differentiate hq).1

private theorem primeLog_deriv_envelope (hq : 1 < q) (ht : 0 < t) (k : ℕ) :
    HasEnvelope (fun p => iteratedDeriv k (primeLog q p)) t := by
  cases k with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact primeLog_envelope hq ht
  | succ k => exact (primeLog_succ hq k).envelope hq ht

theorem summable_iteratedDeriv_primeLog (hq : 1 < q) (hs : 0 < s) (k : ℕ) :
    Summable (fun p => iteratedDeriv k (primeLog q p) s) :=
  (primeLog_deriv_envelope hq hs k).summable le_rfl

private theorem hasDerivAt_primeLog_series (hq : 1 < q) (hs : 0 < s) (k : ℕ) :
    HasDerivAt (fun x => ∑' p, iteratedDeriv k (primeLog q p) x)
      (∑' p, iteratedDeriv (k + 1) (primeLog q p) s) s := by
  have ht := half_pos hs
  refine hasDerivAt_series (F := fun p => iteratedDeriv k (primeLog q p))
    (fun x hx => summable_iteratedDeriv_primeLog hq (ht.trans_le hx) k)
    (primeLog_deriv_envelope hq ht (k + 1)) ?_ (half_lt_self hs)
  intro p x hx
  rw [iteratedDeriv_succ]
  apply DifferentiableAt.hasDerivAt
  cases k with
  | zero =>
    rw [iteratedDeriv_zero]
    exact (hasDerivAt_primeLog hq p (ht.trans_le hx)).differentiableAt
  | succ k => exact ((primeLog_succ hq k).differentiate hq).2 p x (ht.trans_le hx)

theorem hasDerivAt_iteratedDeriv_logProduct (hq : 1 < q) (hs : 0 < s) (k : ℕ) :
    HasDerivAt (iteratedDeriv k (logProduct q))
      (∑' p, iteratedDeriv (k + 1) (primeLog q p) s) s := by
  induction k generalizing s with
  | zero =>
    have h := hasDerivAt_primeLog_series hq hs 0
    simp only [iteratedDeriv_zero] at h ⊢
    exact h
  | succ k ih =>
    rw [iteratedDeriv_succ (f := logProduct q)]
    refine (hasDerivAt_primeLog_series hq hs (k + 1)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact (ih hx).deriv

theorem hasSum_iteratedDeriv_logProduct (hq : 1 < q) (hs : 0 < s) (k : ℕ) :
    HasSum (fun p => iteratedDeriv k (primeLog q p) s) (iteratedDeriv k (logProduct q) s) := by
  cases k with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact (summable_logProduct hq hs).hasSum
  | succ k =>
    rw [iteratedDeriv_succ (f := logProduct q), (hasDerivAt_iteratedDeriv_logProduct hq hs k).deriv]
    exact (summable_iteratedDeriv_primeLog hq hs (k + 1)).hasSum

/-- Each derivative series converges uniformly even on the unbounded interval `[t, ∞)`. -/
theorem tendstoUniformlyOn_iteratedDeriv_logProduct (hq : 1 < q) (ht : 0 < t) (k : ℕ) :
    TendstoUniformlyOn (fun N x => ∑ p ∈ Finset.range N, iteratedDeriv k (primeLog q p) x)
      (iteratedDeriv k (logProduct q)) atTop (Ici t) := by
  obtain ⟨u, hu, hb⟩ := primeLog_deriv_envelope hq ht k
  exact (tendstoUniformlyOn_tsum_nat (f := fun p => iteratedDeriv k (primeLog q p))
    (s := Ici t) hu hb).congr_right fun _ hx =>
      (hasSum_iteratedDeriv_logProduct hq (ht.trans_le hx) k).tsum_eq

theorem contDiffOn_logProduct (hq : 1 < q) : ContDiffOn ℝ ∞ (logProduct q) (Ioi 0) := by
  apply contDiffOn_of_differentiableOn_deriv (n := ⊤)
  intro k _
  have h : DifferentiableOn ℝ (iteratedDeriv k (logProduct q)) (Ioi 0) := fun _ hx =>
    (hasDerivAt_iteratedDeriv_logProduct hq hx k).differentiableAt.differentiableWithinAt
  exact h.congr (iteratedDerivWithin_of_isOpen isOpen_Ioi)

theorem hasDerivAt_logProduct (hq : 1 < q) (hs : 0 < s) :
    HasDerivAt (logProduct q) (-meanCost q s) s := by
  have h := hasDerivAt_iteratedDeriv_logProduct hq hs 0
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
  refine h.congr_deriv ?_
  rw [meanCost, ← tsum_neg]
  exact tsum_congr fun p => (hasDerivAt_primeLog hq p hs).deriv

theorem hasDerivAt_deriv_logProduct (hq : 1 < q) (hs : 0 < s) :
    HasDerivAt (deriv (logProduct q)) (varianceCost q s) s := by
  have h := hasDerivAt_iteratedDeriv_logProduct hq hs 1
  rw [iteratedDeriv_one] at h
  refine h.congr_deriv (tsum_congr fun p => ?_)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_primeLog hq p hs).deriv

theorem hasDerivAt_meanCost (hq : 1 < q) (hs : 0 < s) :
    HasDerivAt (meanCost q) (-varianceCost q s) s := by
  refine (hasDerivAt_deriv_logProduct hq hs).neg.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with x hx
  rw [Pi.neg_apply, (hasDerivAt_logProduct hq hx).deriv, neg_neg]

theorem neg_deriv_logProduct (hq : 1 < q) (hs : 0 < s) :
    -deriv (logProduct q) s = meanCost q s := by
  rw [(hasDerivAt_logProduct hq hs).deriv, neg_neg]

theorem deriv_deriv_logProduct (hq : 1 < q) (hs : 0 < s) :
    deriv (deriv (logProduct q)) s = varianceCost q s :=
  (hasDerivAt_deriv_logProduct hq hs).deriv

/-! The prime and exponent sums can also be taken in one unordered sum. -/

private theorem hasSum_prime_pairs {g : ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    (hn : ∀ p, q < p → ∀ j, 0 ≤ g p j) (hg : ∀ p, q < p → HasSum (g p) (a p))
    (ha : Summable (fun p : ℕ => if q < p ∧ p.Prime then a p else 0)) :
    HasSum (fun z : ℕ × ℕ => if q < z.1 ∧ z.1.Prime then g z.1 z.2 else 0)
      (∑' p : ℕ, if q < p ∧ p.Prime then a p else 0) := by
  let f := fun z : ℕ × ℕ => if q < z.1 ∧ z.1.Prime then g z.1 z.2 else 0
  have h (p : ℕ) : HasSum (fun j => f (p, j)) (if q < p ∧ p.Prime then a p else 0) := by
    by_cases hp : q < p ∧ p.Prime
    · simpa only [f, ite_eq_left hp] using hg p hp.1
    · simp only [f, ite_eq_right hp]
      exact hasSum_zero
  have h0 : 0 ≤ f := by
    intro z
    simp only [f, Pi.zero_apply]
    split
    · next hp => exact hn _ hp.1 _
    · exact le_rfl
  have hf := (summable_prod_of_nonneg h0).mpr
    ⟨fun p => (h p).summable, ha.congr fun p => (h p).tsum_eq.symm⟩
  exact hf.hasSum_iff.mpr (hf.tsum_prod.trans (tsum_congr fun p => (h p).tsum_eq))

theorem hasSum_meanCost_pairs (hq : 1 < q) (hs : 0 < s) :
    HasSum (fun z : ℕ × ℕ => if q < z.1 ∧ z.1.Prime then
      primeExponentCost q z.1 z.2 * localMass q z.1 s z.2 else 0) (-deriv (logProduct q) s) := by
  rw [neg_deriv_logProduct hq hs]
  exact hasSum_prime_pairs (g := fun p j => primeExponentCost q p j * localMass q p s j)
    (a := fun p => localMean q p s)
    (fun _ hp j => mul_nonneg (primeExponentCost_nonneg hq hp j) (localMass_pos hq hp hs j).le)
    (fun _ hp => hasSum_localMean hq hp hs) (summable_localMean hq hs)

theorem hasSum_varianceCost_pairs (hq : 1 < q) (hs : 0 < s) :
    HasSum (fun z : ℕ × ℕ => if q < z.1 ∧ z.1.Prime then
      (primeExponentCost q z.1 z.2 - localMean q z.1 s) ^ 2 * localMass q z.1 s z.2 else 0)
      (deriv (deriv (logProduct q)) s) := by
  rw [deriv_deriv_logProduct hq hs]
  exact hasSum_prime_pairs
    (g := fun p j => (primeExponentCost q p j - localMean q p s) ^ 2 * localMass q p s j)
    (a := fun p => localVariance q p s)
    (fun _ hp j => mul_nonneg (sq_nonneg _) (localMass_pos hq hp hs j).le)
    (fun _ hp => hasSum_localVariance hq hp hs) (summable_localVariance hq hs)

theorem hasSum_scaledVariance_pairs (hq : 1 < q) (hs : 0 < s) :
    HasSum (fun z : ℕ × ℕ => if q < z.1 ∧ z.1.Prime then
      (s * primeExponentCost q z.1 z.2 - s * localMean q z.1 s) ^ 2 * localMass q z.1 s z.2
      else 0) (s ^ 2 * deriv (deriv (logProduct q)) s) := by
  refine ((hasSum_varianceCost_pairs hq hs).mul_left (s ^ 2)).congr_fun fun z => ?_
  split <;> ring

/-! ## Positivity and monotonicity -/

private theorem term_le_prime_sum {f : ℕ → ℝ} (hp : q < p) (hprime : p.Prime)
    (hf : Summable (fun i : ℕ => if q < i ∧ i.Prime then f i else 0))
    (hpos : ∀ i, q < i → 0 < f i) :
    f p ≤ ∑' i : ℕ, if q < i ∧ i.Prime then f i else 0 := by
  refine le_trans (le_of_eq (ite_eq_left (And.intro hp hprime)).symm) (hf.le_tsum p ?_)
  intro i _
  split
  · next h => exact (hpos i h.1).le
  · exact le_rfl

theorem primeLog_le_logProduct (hq : 1 < q) (hp : q < p) (hprime : p.Prime) (hs : 0 < s) :
    Real.log (1 + weight q p s) ≤ logProduct q s :=
  term_le_prime_sum (f := fun p => Real.log (1 + weight q p s)) hp hprime
    (summable_logProduct hq hs) fun _ h =>
      Real.log_pos (lt_add_of_pos_right _ (weight_pos hq h hs))

theorem localMean_le_meanCost (hq : 1 < q) (hp : q < p) (hprime : p.Prime) (hs : 0 < s) :
    localMean q p s ≤ meanCost q s :=
  term_le_prime_sum (f := fun p => localMean q p s) hp hprime
    (summable_localMean hq hs) fun _ h => localMean_pos hq h hs

theorem localVariance_le_varianceCost (hq : 1 < q) (hp : q < p) (hprime : p.Prime) (hs : 0 < s) :
    localVariance q p s ≤ varianceCost q s :=
  term_le_prime_sum (f := fun p => localVariance q p s) hp hprime
    (summable_localVariance hq hs) fun _ h => localVariance_pos hq h hs

theorem logProduct_pos (hq : 1 < q) (hs : 0 < s) : 0 < logProduct q s := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (q + 1)
  exact lt_of_lt_of_le (Real.log_pos (lt_add_of_pos_right _ (weight_pos hq hp hs)))
    (primeLog_le_logProduct hq hp hprime hs)

theorem meanCost_pos (hq : 1 < q) (hs : 0 < s) : 0 < meanCost q s := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (q + 1)
  exact (localMean_pos hq hp hs).trans_le (localMean_le_meanCost hq hp hprime hs)

theorem varianceCost_pos (hq : 1 < q) (hs : 0 < s) : 0 < varianceCost q s := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (q + 1)
  exact (localVariance_pos hq hp hs).trans_le (localVariance_le_varianceCost hq hp hprime hs)

theorem deriv_deriv_logProduct_pos (hq : 1 < q) (hs : 0 < s) :
    0 < deriv (deriv (logProduct q)) s := by
  rw [deriv_deriv_logProduct hq hs]
  exact varianceCost_pos hq hs

theorem continuousOn_meanCost (hq : 1 < q) : ContinuousOn (meanCost q) (Ioi 0) :=
  fun _ hs => (hasDerivAt_meanCost hq hs).continuousAt.continuousWithinAt

theorem strictAntiOn_meanCost (hq : 1 < q) : StrictAntiOn (meanCost q) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) (continuousOn_meanCost hq) ?_
  intro s hs
  have hs' : 0 < s := interior_subset hs
  rw [(hasDerivAt_meanCost hq hs').deriv]
  exact neg_lt_zero.mpr (varianceCost_pos hq hs')

/-! ## The limit as the tilt increases -/

private theorem tendsto_den_atTop (hq : 1 < q) (hp : q < p) :
    Tendsto (fun x => Real.exp (x * costStep q p) - 1) atTop atTop := by
  simp only [sub_eq_add_neg]
  exact tendsto_atTop_add_const_right _ _
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (costStep_pos hq hp)))

theorem tendsto_weight_atTop (hq : 1 < q) (hp : q < p) :
    Tendsto (weight q p) atTop (𝓝 0) :=
  (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const
    (entry_pos hq hp))).div_atTop (tendsto_den_atTop hq hp)

theorem tendsto_activity_atTop (hq : 1 < q) (hp : q < p) :
    Tendsto (activity q p) atTop (𝓝 0) := by
  have hw := tendsto_weight_atTop hq hp
  simpa only [zero_div] using! hw.div (hw.const_add 1) (by norm_num)

theorem tendsto_localMean_atTop (hq : 1 < q) (hp : q < p) :
    Tendsto (localMean q p) atTop (𝓝 0) := by
  have he : Tendsto (meanExcess q p) atTop (𝓝 0) :=
    (tendsto_den_atTop hq hp).const_div_atTop _
  simpa only [zero_mul] using! (tendsto_activity_atTop hq hp).mul
    (he.const_add ((p : ℝ) - 1 + costStep q p))

theorem tendsto_meanCost_atTop (hq : 1 < q) : Tendsto (meanCost q) atTop (𝓝 0) := by
  have h := (mean_envelope hq zero_lt_one).tendsto_tsum (Ici_mem_atTop 1)
    (a := fun _ => 0) summable_zero (fun p => by
      by_cases hp : q < p ∧ p.Prime
      · simp only [ite_eq_left hp]
        exact tendsto_localMean_atTop hq hp.1
      · simp only [ite_eq_right hp]
        exact tendsto_const_nhds)
  simpa only [tsum_zero] using! h

theorem tendsto_logProduct_atTop (hq : 1 < q) : Tendsto (logProduct q) atTop (𝓝 0) := by
  have h := (primeLog_envelope hq zero_lt_one).tendsto_tsum (Ici_mem_atTop 1)
    (a := fun _ => 0) summable_zero (fun p => by
      unfold primeLog
      by_cases hp : q < p ∧ p.Prime
      · simp only [ite_eq_left hp]
        simpa only [add_zero, Real.log_one] using
          ((tendsto_weight_atTop hq hp.1).const_add 1).log (by norm_num)
      · simp only [ite_eq_right hp]
        exact tendsto_const_nhds)
  simpa only [tsum_zero] using! h

/-! ## Fixed-prime limits as the tilt vanishes -/

theorem tendsto_div_exp_sub_one :
    Tendsto (fun x : ℝ => x / (Real.exp x - 1)) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_exp 0).tendsto_slope
  rw [Real.exp_zero] at h
  simpa only [slope_def_field, Real.exp_zero, sub_zero, inv_div, inv_one] using h.inv₀ one_ne_zero

private theorem tendsto_zero_mul_const (a : ℝ) :
    Tendsto (fun x : ℝ => x * a) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [zero_mul] using h.mul_const a

theorem tendsto_mul_meanExcess_nhdsGT_zero (hq : 1 < q) (hp : q < p) :
    Tendsto (fun x => x * meanExcess q p x) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => x * costStep q p) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_zero_mul_const _, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (mul_pos hx (costStep_pos hq hp)).ne'
  simpa only [Function.comp_def, meanExcess, mul_div_assoc] using tendsto_div_exp_sub_one.comp h

theorem tendsto_mul_weight_nhdsGT_zero (hq : 1 < q) (hp : q < p) :
    Tendsto (fun x => x * weight q p x) (𝓝[>] 0) (𝓝 (costStep q p)⁻¹) := by
  have hn := Real.tendsto_exp_nhds_zero_nhds_one.comp
    (show Tendsto (fun x : ℝ => -(x * ((p : ℝ) - 1))) (𝓝[>] 0) (𝓝 0) by
      simpa only [neg_zero] using (tendsto_zero_mul_const ((p : ℝ) - 1)).neg)
  have h := (hn.mul (tendsto_mul_meanExcess_nhdsGT_zero hq hp)).div_const (costStep q p)
  rw [one_mul, one_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have ha := (costStep_pos hq hp).ne'
  have hd := (weight_den_pos hq hp hx).ne'
  simp only [Function.comp_apply, weight, meanExcess]
  field_simp

private theorem unscale_at_zero {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun x => x * f x) (𝓝[>] 0) (𝓝 a)) : Tendsto f (𝓝[>] 0) atTop := by
  refine (tendsto_inv_nhdsGT_zero.atTop_mul_pos ha h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact inv_mul_cancel_left₀ (ne_of_gt hx) _

theorem tendsto_weight_nhdsGT_zero (hq : 1 < q) (hp : q < p) :
    Tendsto (weight q p) (𝓝[>] 0) atTop :=
  unscale_at_zero (inv_pos.mpr (costStep_pos hq hp)) (tendsto_mul_weight_nhdsGT_zero hq hp)

theorem tendsto_activity_nhdsGT_zero (hq : 1 < q) (hp : q < p) :
    Tendsto (activity q p) (𝓝[>] 0) (𝓝 1) := by
  have h := ((tendsto_atTop_add_const_left _ 1
    (tendsto_weight_nhdsGT_zero hq hp)).const_div_atTop 1).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hw := (add_pos one_pos (weight_pos hq hp hx)).ne'
  unfold activity
  field_simp
  ring

theorem tendsto_mul_activeMean_nhdsGT_zero (hq : 1 < q) (hp : q < p) :
    Tendsto (fun x => x * activeMean q p x) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_zero_mul_const ((p : ℝ) - 1 + costStep q p)).add
    (tendsto_mul_meanExcess_nhdsGT_zero hq hp)
  simpa only [activeMean, ← mul_add, zero_add] using h

theorem tendsto_mul_localMean_nhdsGT_zero (hq : 1 < q) (hp : q < p) :
    Tendsto (fun x => x * localMean q p x) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_activity_nhdsGT_zero hq hp).mul (tendsto_mul_activeMean_nhdsGT_zero hq hp)
  simpa only [localMean, mul_left_comm (activity q p _) _ _, one_mul] using h

theorem tendsto_sq_mul_activeVariance_nhdsGT_zero (hq : 1 < q) (hp : q < p) :
    Tendsto (fun x => x ^ 2 * activeVariance q p x) (𝓝[>] 0) (𝓝 1) := by
  have he := tendsto_mul_meanExcess_nhdsGT_zero hq hp
  have h := he.mul ((tendsto_zero_mul_const (costStep q p)).add he)
  rw [zero_add, one_mul] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  unfold activeVariance
  ring

theorem tendsto_sq_mul_localVariance_nhdsGT_zero (hq : 1 < q) (hp : q < p) :
    Tendsto (fun x => x ^ 2 * localVariance q p x) (𝓝[>] 0) (𝓝 1) := by
  have ha := tendsto_activity_nhdsGT_zero hq hp
  have h := ha.mul ((tendsto_sq_mul_activeVariance_nhdsGT_zero hq hp).add
    ((ha.const_sub 1).mul ((tendsto_mul_activeMean_nhdsGT_zero hq hp).pow 2)))
  rw [sub_self, zero_mul, add_zero, one_mul] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  unfold localVariance
  ring

theorem tendsto_localMean_nhdsGT_zero (hq : 1 < q) (hp : q < p) :
    Tendsto (localMean q p) (𝓝[>] 0) atTop :=
  unscale_at_zero one_pos (tendsto_mul_localMean_nhdsGT_zero hq hp)

theorem tendsto_meanCost_nhdsGT_zero (hq : 1 < q) : Tendsto (meanCost q) (𝓝[>] 0) atTop := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (q + 1)
  refine tendsto_atTop_mono' _ ?_ (tendsto_localMean_nhdsGT_zero hq hp)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact localMean_le_meanCost hq hp hprime hx

theorem tendsto_logProduct_nhdsGT_zero (hq : 1 < q) :
    Tendsto (logProduct q) (𝓝[>] 0) atTop := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (q + 1)
  have h := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left _ 1 (tendsto_weight_nhdsGT_zero hq hp))
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact primeLog_le_logProduct hq hp hprime hx

/-! The scaled variance diverges without a prime number theorem: choose as
many fixed primes as needed before taking the limit. This gives no rate. -/

private theorem many_primes (q k : ℕ) :
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, q < p ∧ p.Prime := by
  induction k with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨P, hcard, hP⟩ := ih
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max q (P.sup id) + 1)
    have fresh : p ∉ P := by
      intro h
      have : p ≤ P.sup id := Finset.le_sup (f := id) h
      omega
    refine ⟨insert p P, by rw [Finset.card_insert_of_notMem fresh, hcard], ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact ⟨by omega, hprime⟩
    · exact hP _ h

private theorem tendsto_prime_sum_of_tendsto_one (q : ℕ)
    (hn : ∀ p, q < p → ∀ s, 0 < s → 0 ≤ F p s)
    (hsum : ∀ s, 0 < s → Summable (fun p : ℕ => if q < p ∧ p.Prime then F p s else 0))
    (hl : ∀ p, q < p → Tendsto (F p) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun s => ∑' p : ℕ, if q < p ∧ p.Prime then F p s else 0) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt B
  obtain ⟨P, hcard, hP⟩ := many_primes q k
  have h := tendsto_finsetSum (f := F) (a := fun _ => (1 : ℝ)) P fun p hp => hl p (hP p hp).1
  have hB : B < ∑ _p ∈ P, (1 : ℝ) := by simpa [hcard] using hk
  filter_upwards [h.eventually_const_le hB, self_mem_nhdsWithin] with s hbound hs
  refine hbound.trans <| le_trans (le_of_eq ?_) ((hsum s hs).sum_le_tsum P ?_)
  · exact Finset.sum_congr rfl fun p hp => (ite_eq_left (hP p hp)).symm
  · intro p _
    split
    · next hp => exact hn p hp.1 s hs
    · exact le_rfl

theorem tendsto_sum_activity_nhdsGT_zero (hq : 1 < q) :
    Tendsto (fun s => ∑' p : ℕ, if q < p ∧ p.Prime then activity q p s else 0)
      (𝓝[>] 0) atTop :=
  tendsto_prime_sum_of_tendsto_one (F := activity q) q
    (fun _ hp _ hs => (activity_pos hq hp hs).le) (fun _ hs => summable_activity hq hs)
    (fun _ hp => tendsto_activity_nhdsGT_zero hq hp)

theorem tendsto_mul_meanCost_nhdsGT_zero (hq : 1 < q) :
    Tendsto (fun s => s * meanCost q s) (𝓝[>] 0) atTop := by
  simp only [meanCost, ← tsum_mul_left, mul_ite, mul_zero]
  exact tendsto_prime_sum_of_tendsto_one (F := fun p s => s * localMean q p s) q
    (fun _ hp _ hs => (mul_pos hs (localMean_pos hq hp hs)).le)
    (fun s hs => by simpa only [mul_ite, mul_zero] using (summable_localMean hq hs).mul_left s)
    (fun _ hp => tendsto_mul_localMean_nhdsGT_zero hq hp)

theorem tendsto_sq_mul_varianceCost_nhdsGT_zero (hq : 1 < q) :
    Tendsto (fun s => s ^ 2 * varianceCost q s) (𝓝[>] 0) atTop := by
  simp only [varianceCost, ← tsum_mul_left, mul_ite, mul_zero]
  exact tendsto_prime_sum_of_tendsto_one (F := fun p s => s ^ 2 * localVariance q p s) q
    (fun _ hp _ hs => mul_nonneg (sq_nonneg _) (localVariance_pos hq hp hs).le)
    (fun s hs => by
      simpa only [mul_ite, mul_zero] using (summable_localVariance hq hs).mul_left (s ^ 2))
    (fun _ hp => tendsto_sq_mul_localVariance_nhdsGT_zero hq hp)

/-! ## Existence, uniqueness and minimization at the saddle -/

variable {y : ℝ}

theorem existsUnique_meanCost (hq : 1 < q) (hy : 0 < y) :
    ∃! s : ℝ, 0 < s ∧ meanCost q s = y := by
  have h := isPreconnected_Ioi.intermediate_value_Ioi
    (le_principal_iff.mpr (Ioi_mem_atTop (0 : ℝ))) (le_principal_iff.mpr self_mem_nhdsWithin)
    (continuousOn_meanCost hq) (tendsto_meanCost_atTop hq) (tendsto_meanCost_nhdsGT_zero hq)
  obtain ⟨s, hs, he⟩ := h hy
  exact ⟨s, ⟨hs, he⟩, fun _ ht => (strictAntiOn_meanCost hq).injOn ht.1 hs (ht.2.trans he.symm)⟩

/-- The saddle equation in the counting formula, for every positive cutoff. -/
theorem existsUnique_saddle (hq : 1 < q) (hy : 0 < y) :
    ∃! s : ℝ, 0 < s ∧ -deriv (logProduct q) s = y := by
  obtain ⟨s, ⟨hs, he⟩, hu⟩ := existsUnique_meanCost hq hy
  refine ⟨s, ⟨hs, (neg_deriv_logProduct hq hs).trans he⟩, fun t ht => hu t ?_⟩
  exact ⟨ht.1, (neg_deriv_logProduct hq ht.1).symm.trans ht.2⟩

/-- `saddle q y` uses the shifted cutoff `y`, not the original size bound. -/
def saddle (q : ℕ) (y : ℝ) : ℝ :=
  if h : 1 < q ∧ 0 < y then (existsUnique_saddle h.1 h.2).exists.choose else 0

theorem saddle_spec (hq : 1 < q) (hy : 0 < y) :
    0 < saddle q y ∧ -deriv (logProduct q) (saddle q y) = y := by
  unfold saddle
  split
  · exact (existsUnique_saddle hq hy).exists.choose_spec
  · next h => exact (h ⟨hq, hy⟩).elim

theorem saddle_pos (hq : 1 < q) (hy : 0 < y) : 0 < saddle q y :=
  (saddle_spec hq hy).1

theorem meanCost_saddle (hq : 1 < q) (hy : 0 < y) : meanCost q (saddle q y) = y :=
  (neg_deriv_logProduct hq (saddle_pos hq hy)).symm.trans (saddle_spec hq hy).2

theorem saddle_meanCost (hq : 1 < q) (hs : 0 < s) : saddle q (meanCost q s) = s :=
  (strictAntiOn_meanCost hq).injOn (saddle_pos hq (meanCost_pos hq hs)) hs
    (meanCost_saddle hq (meanCost_pos hq hs))

theorem strictAntiOn_saddle (hq : 1 < q) : StrictAntiOn (saddle q) (Ioi 0) := by
  intro x hx y hy hxy
  apply ((strictAntiOn_meanCost hq).lt_iff_gt (saddle_pos hq hx) (saddle_pos hq hy)).mp
  rwa [meanCost_saddle hq hx, meanCost_saddle hq hy]

theorem continuousAt_saddle (hq : 1 < q) (hy : 0 < y) : ContinuousAt (saddle q) y := by
  have h := strictAntiOn_meanCost hq
  have hs := saddle_pos hq hy
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    by_cases ha' : 0 < a
    · have hu := h ha' hs ha
      rw [meanCost_saddle hq hy] at hu
      filter_upwards [Ioi_mem_nhds hy, Iio_mem_nhds hu] with x hx hx'
      apply (h.lt_iff_gt (saddle_pos hq hx) ha').mp
      rwa [meanCost_saddle hq hx]
    · filter_upwards [Ioi_mem_nhds hy] with x hx
      exact (le_of_not_gt ha').trans_lt (saddle_pos hq hx)
  · intro b hb
    have hb' := hs.trans hb
    have hl := h hs hb' hb
    rw [meanCost_saddle hq hy] at hl
    filter_upwards [Ioi_mem_nhds hy, Ioi_mem_nhds hl] with x hx hx'
    apply (h.lt_iff_gt hb' (saddle_pos hq hx)).mp
    rwa [meanCost_saddle hq hx]

theorem hasDerivAt_saddle (hq : 1 < q) (hy : 0 < y) :
    HasDerivAt (saddle q) (-(varianceCost q (saddle q y))⁻¹) y := by
  have hs := saddle_pos hq hy
  rw [← inv_neg]
  apply (hasDerivAt_meanCost hq hs).of_local_left_inverse (continuousAt_saddle hq hy)
    (neg_ne_zero.mpr (varianceCost_pos hq hs).ne')
  filter_upwards [Ioi_mem_nhds hy] with x hx
  exact meanCost_saddle hq hx

theorem hasDerivAt_saddle_value (hq : 1 < q) (hy : 0 < y) :
    HasDerivAt (fun x => logProduct q (saddle q x) + saddle q x * x) (saddle q y) y := by
  have hd := hasDerivAt_saddle hq hy
  have hk := (hasDerivAt_logProduct hq (saddle_pos hq hy)).comp y hd
  refine (hk.fun_add (hd.fun_mul (hasDerivAt_id' y))).congr_deriv ?_
  rw [meanCost_saddle hq hy]
  ring

theorem tendsto_saddle_atTop (hq : 1 < q) : Tendsto (saddle q) atTop (𝓝[>] 0) := by
  have hpos : ∀ᶠ y : ℝ in atTop, 0 < saddle q y :=
    (eventually_gt_atTop 0).mono fun _ hy => saddle_pos hq hy
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, ?_⟩, hpos⟩
  · exact fun _ hx => hpos.mono fun _ hy => hx.trans hy
  · intro t ht
    filter_upwards [eventually_gt_atTop (meanCost q t), eventually_gt_atTop 0] with y h hy
    apply ((strictAntiOn_meanCost hq).lt_iff_gt ht (saddle_pos hq hy)).mp
    rwa [meanCost_saddle hq hy]

theorem tendsto_saddle_mul_cutoff (hq : 1 < q) :
    Tendsto (fun y => saddle q y * y) atTop atTop := by
  refine ((tendsto_mul_meanCost_nhdsGT_zero hq).comp (tendsto_saddle_atTop hq)).congr' ?_
  filter_upwards [Ioi_mem_atTop 0] with y hy
  simp only [Function.comp_apply, meanCost_saddle hq hy]

theorem tendsto_scaledVariance_saddle (hq : 1 < q) :
    Tendsto (fun y => saddle q y ^ 2 * deriv (deriv (logProduct q)) (saddle q y)) atTop atTop := by
  refine ((tendsto_sq_mul_varianceCost_nhdsGT_zero hq).comp (tendsto_saddle_atTop hq)).congr' ?_
  filter_upwards [Ioi_mem_atTop 0] with y hy
  simp only [Function.comp_apply, deriv_deriv_logProduct hq (saddle_pos hq hy)]

theorem saddle_strict_min (hq : 1 < q) (hy : 0 < y) (hs : 0 < s) (hne : s ≠ saddle q y) :
    logProduct q (saddle q y) + saddle q y * y < logProduct q s + s * y := by
  let f := fun x => logProduct q x + x * y
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (y - meanCost q x) x := by
    refine ((hasDerivAt_logProduct hq hx).add ((hasDerivAt_id' x).mul_const y)).congr_deriv ?_
    ring
  have secant (a b : ℝ) (ha : 0 < a) (hab : a < b) :
      ∃ c ∈ Ioo a b, (y - meanCost q c) * (b - a) = f b - f a := by
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f (fun x => y - meanCost q x) hab
      (fun x hx => (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (ha.trans hx.1))
    exact ⟨c, hc, (eq_div_iff (sub_pos.mpr hab).ne').mp he⟩
  have h0 := saddle_pos hq hy
  change f (saddle q y) < f s
  rcases hne.lt_or_gt with h | h
  · obtain ⟨c, hc, he⟩ := secant s (saddle q y) hs h
    have hc' := strictAntiOn_meanCost hq (hs.trans hc.1) h0 hc.2
    rw [meanCost_saddle hq hy] at hc'
    rw [← sub_neg, ← he]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hc') (sub_pos.mpr h)
  · obtain ⟨c, hc, he⟩ := secant (saddle q y) s h0 h
    have hc' := strictAntiOn_meanCost hq h0 (h0.trans hc.1) hc.1
    rw [meanCost_saddle hq hy] at hc'
    rw [← sub_pos, ← he]
    exact mul_pos (sub_pos.mpr hc') (sub_pos.mpr h)

theorem saddle_isMinOn (hq : 1 < q) (hy : 0 < y) :
    IsMinOn (fun x => logProduct q x + x * y) (Ioi 0) (saddle q y) := by
  rw [isMinOn_iff]
  intro x hx
  by_cases h : x = saddle q y
  · rw [h]
  · exact (saddle_strict_min hq hy hx h).le

/-! ## Scaled moments in Section 3

Write `A` for the conditional mean and `h` for the activity. The local
variance is at most `2 h A²` and the third absolute centered moment is at
most `7 h A³`. The bounds below use the actual geometric series, including
the atom at zero for an inactive prime.
-/

theorem activeVariance_le_sq (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    activeVariance q p s ≤ activeMean q p s ^ 2 := by
  have hb := entry_pos hq hp
  have ha := costStep_pos hq hp
  have he := meanExcess_pos hq hp hs
  rw [pow_two, activeVariance, activeMean]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem localVariance_le (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    localVariance q p s ≤ 2 * (activity q p s * activeMean q p s ^ 2) := by
  have ha := activity_pos hq hp hs
  have h := mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) ha.le)
    (sq_nonneg (activeMean q p s))
  rw [one_mul] at h
  unfold localVariance
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (activeVariance_le_sq hq hp hs) h) ha.le]

theorem hasDerivAt_activeVariance (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasDerivAt (activeVariance q p)
      (-(activeVariance q p s * (costStep q p + 2 * meanExcess q p s))) s := by
  have h := hasDerivAt_meanExcess hq hp hs
  refine (h.fun_mul (h.const_add (costStep q p))).congr_deriv ?_
  ring

private def activeThird (q p : ℕ) (s : ℝ) : ℝ :=
  activeMean q p s ^ 3 + 3 * activeMean q p s * activeVariance q p s +
    activeVariance q p s * (costStep q p + 2 * meanExcess q p s)

private theorem hasSum_localThird (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    HasSum (fun j => primeExponentCost q p j ^ 3 * localMass q p s j)
      (activity q p s * activeThird q p s) := by
  have h : HasSum (fun j => momentTerm q p 3 j s) (weight q p s * activeThird q p s) := by
    refine hasSum_next_moment hq hp hs 2
      (f := fun x => weight q p x * (activeVariance q p x + activeMean q p x ^ 2))
      (fun _ hx => hasSum_sq_primeCostWeight hq hp hx) ?_
    have h₂ := (hasDerivAt_activeVariance hq hp hs).fun_add
      ((hasDerivAt_activeMean hq hp hs).pow 2)
    refine ((hasDerivAt_weight hq hp hs).fun_mul h₂).congr_deriv ?_
    unfold activeThird
    norm_num
    ring
  rw [activity, div_mul_eq_mul_div]
  exact (h.div_const _).congr_fun fun j => (mul_div_assoc _ _ _).symm

private theorem activeThird_le (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    activeThird q p s ≤ 6 * activeMean q p s ^ 3 := by
  have hA := activeMean_pos hq hp hs
  have hv := activeVariance_le_sq hq hp hs
  have ha := costStep_pos hq hp
  have he := meanExcess_pos hq hp hs
  have h : costStep q p + 2 * meanExcess q p s ≤ 2 * activeMean q p s := by
    unfold activeMean
    linarith only [ha, entry_pos hq hp]
  calc
    activeThird q p s ≤ activeMean q p s ^ 3 + 3 * activeMean q p s * activeMean q p s ^ 2 +
        activeMean q p s ^ 2 * (2 * activeMean q p s) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (by positivity)))
        (mul_le_mul hv h (by positivity) (sq_nonneg _))
    _ = _ := by ring

def localThirdTerm (q p : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  |s * primeExponentCost q p j - s * localMean q p s| ^ 3 * localMass q p s j

/-- The sum of the third absolute centered moments of the contributions to `s C`. -/
def scaledThirdMoment (q : ℕ) (s : ℝ) : ℝ :=
  ∑' p : ℕ, if q < p ∧ p.Prime then ∑' j, localThirdTerm q p s j else 0

theorem localThirdTerm_nonneg (hq : 1 < q) (hp : q < p) (hs : 0 < s) (j : ℕ) :
    0 ≤ localThirdTerm q p s j :=
  mul_nonneg (pow_nonneg (abs_nonneg _) _) (localMass_pos hq hp hs j).le

private theorem abs_sub_cube_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ^ 3 ≤ a ^ 3 + b ^ 3 := by
  rcases le_total a b with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self b ha) 3).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self a hb) 3).trans
      (le_add_of_nonneg_right (by positivity))

theorem localThird_bound (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    Summable (localThirdTerm q p s) ∧
      ∑' j, localThirdTerm q p s j ≤ 7 * (activity q p s * (s * activeMean q p s) ^ 3) := by
  have h := ((hasSum_localThird hq hp hs).mul_left (s ^ 3)).add
    ((hasSum_localMass hq hp hs).mul_left ((s * localMean q p s) ^ 3))
  have hb (j : ℕ) : localThirdTerm q p s j ≤
      s ^ 3 * (primeExponentCost q p j ^ 3 * localMass q p s j) +
      (s * localMean q p s) ^ 3 * localMass q p s j := by
    have he := abs_sub_cube_le (mul_nonneg hs.le (primeExponentCost_nonneg hq hp j))
      (mul_nonneg hs.le (localMean_pos hq hp hs).le)
    refine (mul_le_mul_of_nonneg_right he (localMass_pos hq hp hs j).le).trans_eq ?_
    ring
  have hsum := h.summable.of_nonneg_of_le (localThirdTerm_nonneg hq hp hs) hb
  refine ⟨hsum, (hsum.tsum_le_tsum hb h.summable).trans ?_⟩
  rw [h.tsum_eq, mul_one]
  have ha := activity_pos hq hp hs
  have hm := activeMean_pos hq hp hs
  have h₁ := mul_le_mul_of_nonneg_left (activeThird_le hq hp hs)
    (mul_nonneg (pow_nonneg hs.le 3) ha.le)
  have h₂ := mul_le_mul_of_nonneg_right
    (pow_le_of_le_one ha.le (activity_lt_one hq hp hs).le (by decide : 3 ≠ 0))
    (show 0 ≤ (s * activeMean q p s) ^ 3 by positivity)
  unfold localMean
  linarith only [h₁, h₂]

private def momentBoundTerm (q k p : ℕ) (s : ℝ) : ℝ :=
  if q < p ∧ p.Prime then activity q p s * (s * activeMean q p s) ^ k else 0

private theorem momentBoundTerm_nonneg (hq : 1 < q) (hs : 0 < s) (k p : ℕ) :
    0 ≤ momentBoundTerm q k p s := by
  unfold momentBoundTerm
  split
  · next hp =>
    exact mul_nonneg (activity_pos hq hp.1 hs).le
      (pow_nonneg (mul_pos hs (activeMean_pos hq hp.1 hs)).le k)
  · exact le_rfl

private theorem summable_momentBoundTerm (hq : 1 < q) (hs : 0 < s) (k : ℕ) :
    Summable (fun p => momentBoundTerm q k p s) := by
  have hc : Coeff q (fun p x => activeMean q p x ^ k) := by
    induction k with
    | zero =>
      simp only [pow_zero]
      exact .const 1
    | succ k ih =>
      simp only [pow_succ]
      exact .mul ih .mean
  have h : ActivityTerm q (fun p x => if q < p ∧ p.Prime then
      activity q p x * activeMean q p x ^ k else 0) := ⟨_, hc, fun _ _ _ => rfl⟩
  refine (((h.envelope hq hs).summable le_rfl).mul_left (s ^ k)).congr fun p => ?_
  simp only [momentBoundTerm, mul_ite, mul_zero, mul_pow, mul_left_comm (s ^ k)]

private theorem scaledVariance_le_sum (hq : 1 < q) (hs : 0 < s) :
    s ^ 2 * varianceCost q s ≤ 2 * ∑' p, momentBoundTerm q 2 p s := by
  rw [varianceCost, ← tsum_mul_left, ← tsum_mul_left]
  refine ((summable_localVariance hq hs).mul_left (s ^ 2)).tsum_le_tsum ?_
    ((summable_momentBoundTerm hq hs 2).mul_left 2)
  intro p
  unfold momentBoundTerm
  split
  · next hp =>
    refine (mul_le_mul_of_nonneg_left (localVariance_le hq hp.1 hs) (sq_nonneg s)).trans_eq ?_
    ring
  · simp

private theorem thirdMoment_majorant (hq : 1 < q) (hs : 0 < s) (p : ℕ) :
    (if q < p ∧ p.Prime then ∑' j, localThirdTerm q p s j else 0) ∈
      Icc (0 : ℝ) (7 * momentBoundTerm q 3 p s) := by
  unfold momentBoundTerm
  split
  · next hp => exact ⟨tsum_nonneg (localThirdTerm_nonneg hq hp.1 hs),
      (localThird_bound hq hp.1 hs).2⟩
  · simp

theorem summable_scaledThirdMoment (hq : 1 < q) (hs : 0 < s) :
    Summable (fun p : ℕ => if q < p ∧ p.Prime then ∑' j, localThirdTerm q p s j else 0) :=
  ((summable_momentBoundTerm hq hs 3).mul_left 7).of_nonneg_of_le
    (fun p => (thirdMoment_majorant hq hs p).1) (fun p => (thirdMoment_majorant hq hs p).2)

theorem hasSum_scaledThirdMoment_pairs (hq : 1 < q) (hs : 0 < s) :
    HasSum (fun z : ℕ × ℕ => if q < z.1 ∧ z.1.Prime then
      |s * primeExponentCost q z.1 z.2 - s * localMean q z.1 s| ^ 3 * localMass q z.1 s z.2
      else 0) (scaledThirdMoment q s) :=
  hasSum_prime_pairs (g := fun p => localThirdTerm q p s)
    (a := fun p => ∑' j, localThirdTerm q p s j)
    (fun _ hp => localThirdTerm_nonneg hq hp hs) (fun _ hp => (localThird_bound hq hp hs).1.hasSum)
    (summable_scaledThirdMoment hq hs)

private theorem scaledThirdMoment_le_sum (hq : 1 < q) (hs : 0 < s) :
    scaledThirdMoment q s ≤ 7 * ∑' p, momentBoundTerm q 3 p s := by
  rw [← tsum_mul_left]
  exact (summable_scaledThirdMoment hq hs).tsum_le_tsum
    (fun p => (thirdMoment_majorant hq hs p).2) ((summable_momentBoundTerm hq hs 3).mul_left 7)

/-! ## Upper bounds for the moment sums

There are `O(1/s)` primes up to `4 log(1/s) / s` by Chebyshev's upper
bound. In the tail we absorb the polynomial in half the exponential and
sum a geometric series over all integers.
-/

open Asymptotics

private def logTilt (s : ℝ) := Real.log (1 / s)

private theorem tendsto_logTilt : Tendsto logTilt (𝓝[>] 0) atTop := by
  unfold logTilt
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

private theorem tendsto_cutoff {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s => a * logTilt s / s) (𝓝[>] 0) atTop := by
  simp only [div_eq_mul_inv]
  exact (tendsto_logTilt.const_mul_atTop ha).atTop_mul_atTop₀ tendsto_inv_nhdsGT_zero

private theorem exp_neg_logTilt (hs : 0 < s) : Real.exp (-logTilt s) = s := by
  rw [logTilt, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

private theorem eventually_count_upper :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (⌊4 * logTilt s / s⌋₊.primeCounting : ℝ) ≤
      4 * (Real.log 4 + 1) / s := by
  have hπ := (tendsto_cutoff (by norm_num : (0 : ℝ) < 4)).eventually
    (Chebyshev.eventually_primeCounting_le zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, tendsto_logTilt.eventually_ge_atTop 1, hπ] with s hs hL h
  have hs' : 0 < s := hs
  have hL' : 0 < logTilt s := zero_lt_one.trans_le hL
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hl : logTilt s ≤ Real.log (4 * logTilt s / s) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hs'.le)
  refine h.trans ((div_le_div_of_nonneg_left (by positivity) hL' hl).trans_eq ?_)
  field_simp

private def stepBound (q : ℕ) := 2 + 1 / Real.log q

private theorem stepBound_pos (hq : 1 < q) : 0 < stepBound q := by
  have hl : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  unfold stepBound
  positivity

theorem scaled_activeMean_le (hq : 1 < q) (hp : q < p) (hs : 0 < s)
    {T : ℝ} (hT : 1 ≤ T) (hsp : s * p ≤ T) :
    s * activeMean q p s ≤ (2 + 1 / Real.log q) * T := by
  have hl : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have ha : s * costStep q p ≤ (1 / Real.log q) * T := by
    refine (mul_le_mul_of_nonneg_left (costStep_le hq p) hs.le).trans ?_
    rw [← mul_div_assoc, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right hsp hl.le
  have he := mul_le_mul_of_nonneg_left (meanExcess_le hq hp hs) hs.le
  rw [mul_div_cancel₀ _ hs.ne'] at he
  unfold activeMean
  linarith only [hs, hsp, ha, he, hT]

private theorem momentBound_head (hq : 1 < q) (hs : 0 < s) (hL : 1 ≤ logTilt s)
    (k N : ℕ) (hN : (N : ℝ) ≤ 4 * logTilt s / s) :
    ∑ p ∈ Finset.range (N + 1), momentBoundTerm q k p s ≤
      N.primeCounting * (stepBound q * (4 * logTilt s)) ^ k := by
  let B := (stepBound q * (4 * logTilt s)) ^ k
  have hB : 0 ≤ B := pow_nonneg
    (mul_nonneg (stepBound_pos hq).le (by linarith)) k
  calc
    _ ≤ ∑ p ∈ Finset.range (N + 1), if p.Prime then B else 0 := by
      refine Finset.sum_le_sum fun p hp => ?_
      unfold momentBoundTerm
      by_cases h : q < p ∧ p.Prime
      · rw [ite_eq_left h, ite_eq_left h.2]
        have hsp : s * p ≤ 4 * logTilt s := by
          rw [mul_comm, ← le_div_iff₀ hs]
          exact le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hp))) hN
        have hu := scaled_activeMean_le hq h.1 hs (by linarith : 1 ≤ 4 * logTilt s) hsp
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (mul_pos hs (activeMean_pos hq h.1 hs)).le hu k) (activity_pos hq h.1 hs).le).trans ?_
        exact mul_le_of_le_one_left hB (activity_lt_one hq h.1 hs).le
      · rw [ite_eq_right h]
        split
        · exact hB
        · exact le_rfl
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Nat.primesLE_eq_filter_range,
        Nat.primesLE_card_eq_primeCounting]

private theorem half_exp_dominates_pow (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, 0 ≤ u →
      u ^ k * Real.exp (-u) ≤ B * Real.exp (-(u / 2)) := by
  let a := (1 / 2 : ℝ) / ((k : ℝ) + 1)
  have ha : 0 < a := by unfold a; positivity
  have hk : (k : ℝ) * a ≤ 1 / 2 := by
    unfold a
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨(1 / a) ^ k, by positivity, fun u hu => ?_⟩
  have h : u ≤ Real.exp (a * u) / a := by
    rw [le_div_iff₀ ha, mul_comm]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    _ ≤ (Real.exp (a * u) / a) ^ k * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu h k) (Real.exp_pos _).le
    _ = (1 / a) ^ k * Real.exp (k * (a * u) + -u) := by
      rw [Real.exp_add, Real.exp_nat_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_monotone _) (by positivity)
      linarith only [mul_le_mul_of_nonneg_right hk hu]

private theorem momentBound_tail_term (hq : 1 < q) (hs : 0 < s) (hs1 : s ≤ 1) (k : ℕ)
    {B : ℝ} (hB : 0 < B)
    (hb : ∀ u : ℝ, 0 ≤ u → u ^ k * Real.exp (-u) ≤ B * Real.exp (-(u / 2)))
    (hsp : 1 ≤ s * p) :
    momentBoundTerm q k p s ≤
      (Real.exp 1 / costStep q (q + 1) * stepBound q ^ k * B) / s *
        Real.exp (-(s * p / 2)) := by
  have hmin := costStep_pos hq (Nat.lt_succ_self q)
  have hD := stepBound_pos hq
  unfold momentBoundTerm
  split
  · next hp =>
    have hw := (activity_le_weight hq hp.1 hs).trans (weight_le_exp hq hp.1 hs le_rfl)
    rw [neg_mul] at hw
    have hw' := hw.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.exp_monotone hs1) (by positivity))
      (Real.exp_pos _).le)
    have hu := scaled_activeMean_le hq hp.1 hs hsp le_rfl
    have hl := mul_pos hs (activeMean_pos hq hp.1 hs)
    calc
      _ ≤ Real.exp 1 / (s * costStep q (q + 1)) * Real.exp (-(s * p)) *
          (stepBound q * (s * p)) ^ k :=
        mul_le_mul hw' (pow_le_pow_left₀ hl.le hu k) (pow_nonneg hl.le _) (by positivity)
      _ = (Real.exp 1 / costStep q (q + 1) * stepBound q ^ k) / s *
          ((s * p) ^ k * Real.exp (-(s * p))) := by ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (hb (s * p) (by positivity)) (by positivity)).trans_eq ?_
        ring
  · positivity

private theorem inv_geometric_le (hs : 0 < s) (hs1 : s ≤ 1) :
    (1 - Real.exp (-(s / 2)))⁻¹ ≤ 3 / s := by
  have h0 := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hs)))
  rw [← one_div, div_le_div_iff₀ h0 hs, one_mul, Real.exp_neg]
  have h : 0 < s / 2 + 1 := by positivity
  have hle := one_div_le_one_div_of_le h (Real.add_one_le_exp (s / 2))
  rw [one_div, one_div] at hle
  have hu : s ≤ 3 * (1 - (s / 2 + 1)⁻¹) := by
    field_simp
    nlinarith
  linarith only [hle, hu]

private theorem exp_half_tail_le (hs : 0 < s) (hs1 : s ≤ 1)
    (N : ℕ) (hN : 4 * logTilt s / s ≤ (N : ℝ)) :
    Summable (fun i : ℕ => Real.exp (-(s * (↑(i + N) : ℝ) / 2))) ∧
      (∑' i : ℕ, Real.exp (-(s * (↑(i + N) : ℝ) / 2))) ≤ 3 * s := by
  have hr := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hs))
  have hgeom := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
    (Real.exp (-(s * N / 2)))
  have h : HasSum (fun i : ℕ => Real.exp (-(s * (↑(i + N) : ℝ) / 2)))
      (Real.exp (-(s * N / 2)) * (1 - Real.exp (-(s / 2)))⁻¹) := by
    refine hgeom.congr_fun fun i => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_add]
    congr 1
    ring
  refine ⟨h.summable, ?_⟩
  have hu : Real.exp (-(s * N / 2)) ≤ s ^ 2 := by
    have hN' := (div_le_iff₀ hs).mp hN
    calc
      _ ≤ Real.exp (-logTilt s + -logTilt s) := Real.exp_monotone (by linarith only [hN'])
      _ = _ := by rw [Real.exp_add, exp_neg_logTilt hs, pow_two]
  rw [h.tsum_eq]
  refine (mul_le_mul hu (inv_geometric_le hs hs1) (inv_pos.mpr (sub_pos.mpr hr)).le
    (sq_nonneg _)).trans_eq ?_
  field_simp

private theorem momentBound_tail (hq : 1 < q) (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → 1 ≤ logTilt s →
      ∀ N : ℕ, 4 * logTilt s / s ≤ (N : ℝ) →
        (∑' i : ℕ, momentBoundTerm q k (i + N) s) ≤ A := by
  obtain ⟨B, hB, hb⟩ := half_exp_dominates_pow k
  let C := Real.exp 1 / costStep q (q + 1) * stepBound q ^ k * B
  have hC : 0 < C := by
    have hm := costStep_pos hq (Nat.lt_succ_self q)
    have hD := stepBound_pos hq
    unfold C
    positivity
  refine ⟨3 * C, by positivity, fun s hs hs1 hL N hN => ?_⟩
  obtain ⟨hsum, hu⟩ := exp_half_tail_le hs hs1 N hN
  have htail := (summable_nat_add_iff N).mpr (summable_momentBoundTerm hq hs k)
  refine (htail.tsum_le_tsum ?_ (hsum.mul_left (C / s))).trans ?_
  · intro i
    have hn := (div_le_iff₀ hs).mp hN
    have hi : 0 ≤ s * i := by positivity
    apply momentBound_tail_term hq hs hs1 k hB hb
    rw [Nat.cast_add]
    linarith only [hL, hn, hi]
  · rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
    field_simp

private theorem momentBound_sum_upper (hq : 1 < q) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∑' p, momentBoundTerm q k p s) ≤ C * (logTilt s ^ k / s) := by
  obtain ⟨A, hA, htail⟩ := momentBound_tail hq k
  let B := 4 * (Real.log 4 + 1)
  have hB : 0 < B := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    unfold B
    positivity
  have hD := stepBound_pos hq
  refine ⟨B * (stepBound q * 4) ^ k + A, by positivity, ?_⟩
  have hs1 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const zero_lt_one
  filter_upwards [self_mem_nhdsWithin, hs1, tendsto_logTilt.eventually_ge_atTop 1,
    eventually_count_upper] with s hs h1 hL hπ
  have hs' : 0 < s := hs
  have hL' := zero_lt_one.trans_le hL
  let N := ⌊4 * logTilt s / s⌋₊
  have hn : (N : ℝ) ≤ 4 * logTilt s / s := Nat.floor_le (by positivity)
  have hn' : 4 * logTilt s / s ≤ ((N + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  rw [← (summable_momentBoundTerm hq hs' k).sum_add_tsum_nat_add (N + 1), add_mul]
  refine add_le_add ((momentBound_head hq hs' hL k N hn).trans ?_)
    ((htail s hs' h1 hL _ hn').trans ?_)
  · refine (mul_le_mul_of_nonneg_right (show (N.primeCounting : ℝ) ≤ B / s from hπ)
      (by positivity)).trans_eq ?_
    ring
  · exact le_mul_of_one_le_right hA.le ((one_le_div hs').mpr (h1.trans (one_le_pow₀ hL)))

/-- The upper bound for `V = s² K''(s)` in the moment estimates. -/
theorem isBigO_scaledVariance (hq : 1 < q) :
    (fun s => s ^ 2 * deriv (deriv (logProduct q)) s) =O[𝓝[>] 0]
      fun s => Real.log (1 / s) ^ 2 / s := by
  obtain ⟨C, hC, h⟩ := momentBound_sum_upper hq 2
  refine isBigO_iff.mpr ⟨2 * C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h] with s hs hu
  rw [deriv_deriv_logProduct hq hs,
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg s) (varianceCost_pos hq hs).le), mul_assoc]
  refine (scaledVariance_le_sum hq hs).trans (mul_le_mul_of_nonneg_left (hu.trans ?_) zero_le_two)
  exact mul_le_mul_of_nonneg_left (Real.le_norm_self _) hC.le

/-- `M^(3) = O(log(1/s)³ / s)` for the scaled centered cost. -/
theorem isBigO_scaledThirdMoment (hq : 1 < q) :
    scaledThirdMoment q =O[𝓝[>] 0] fun s => Real.log (1 / s) ^ 3 / s := by
  obtain ⟨C, hC, h⟩ := momentBound_sum_upper hq 3
  refine isBigO_iff.mpr ⟨7 * C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h] with s hs hu
  have hn : 0 ≤ scaledThirdMoment q s := tsum_nonneg fun p => (thirdMoment_majorant hq hs p).1
  rw [Real.norm_of_nonneg hn, mul_assoc]
  refine (scaledThirdMoment_le_sum hq hs).trans (mul_le_mul_of_nonneg_left (hu.trans ?_)
    (by norm_num))
  exact mul_le_mul_of_nonneg_left (Real.le_norm_self _) hC.le

/-! ## Lower bound for the scaled variance

Keep every prime above `q` up to `log(1/s) / (2s)`. On this interval both
the activity and `s` times the mean excess are at least `1/2` for small
enough `s`. Chebyshev's lower bound counts the primes in this longer
initial interval, so a short-interval prime number theorem is unnecessary.
-/

private theorem log_le_twice_logTilt (hs : 0 < s) (hL : 1 ≤ logTilt s)
    {u : ℝ} (hu : 0 < u) (hx : u ≤ 1 / 2 * logTilt s / s) :
    Real.log u ≤ 2 * logTilt s := by
  have hL' := zero_lt_one.trans_le hL
  have h : u ≤ logTilt s * (1 / s) := by
    rw [← mul_div_assoc, mul_one]
    exact hx.trans (div_le_div_of_nonneg_right (by linarith) hs.le)
  refine (Real.log_le_log hu h).trans ?_
  rw [Real.log_mul hL'.ne' (by positivity)]
  change Real.log (logTilt s) + logTilt s ≤ 2 * logTilt s
  linarith only [Real.log_le_self hL'.le]

private theorem eventually_small_step (hq : 1 < q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      2 * (s * (2 * logTilt s / Real.log q)) ≤ Real.exp (-(logTilt s / 2)) := by
  have hc : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_logTilt.atTop_div_const zero_lt_two)
  filter_upwards [self_mem_nhdsWithin, h.eventually_le_const
    (show 0 < Real.log q / 8 by positivity)] with s hs hu
  simp only [Function.comp_apply, pow_one] at hu
  have he : Real.exp (-(logTilt s / 2)) * Real.exp (-(logTilt s / 2)) = s := by
    rw [← Real.exp_add, show -(logTilt s / 2) + -(logTilt s / 2) = -logTilt s by ring,
      exp_neg_logTilt hs]
  have he' := congrArg (fun x => x * logTilt s) he
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_right hu (Real.exp_pos (-(logTilt s / 2))).le, he']

private theorem lower_in_initial_interval (hq : 1 < q) (hp : q < p) (hs : 0 < s)
    (hL : 1 ≤ logTilt s) (hx : (p : ℝ) ≤ 1 / 2 * logTilt s / s)
    (hsmall : 2 * (s * (2 * logTilt s / Real.log q)) ≤ Real.exp (-(logTilt s / 2))) :
    1 / 2 ≤ activity q p s ∧ 1 / 2 ≤ s * meanExcess q p s := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have ha : costStep q p ≤ 2 * logTilt s / Real.log q :=
    div_le_div_of_nonneg_right (log_le_twice_logTilt hs hL (by positivity)
      ((div_le_self (by positivity) hq'.le).trans hx)) (Real.log_pos hq').le
  have hstep := mul_pos hs (costStep_pos hq hp)
  have hu := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hs.le)
    zero_le_two).trans hsmall
  have hd := weight_den_pos hq hp hs
  have hu' : s * costStep q p ≤ 1 := by
    have he := Real.exp_le_one_iff.mpr (show -(logTilt s / 2) ≤ 0 by linarith)
    linarith only [hu, he]
  have he := Real.abs_exp_sub_one_le ((abs_of_pos hstep).trans_le hu')
  rw [abs_of_pos hd, abs_of_pos hstep] at he
  have hw : 1 ≤ weight q p s := by
    refine (one_le_div hd).mpr (he.trans (hu.trans (Real.exp_monotone ?_)))
    linarith only [hs, (le_div_iff₀ hs).mp hx]
  constructor
  · rw [activity, div_le_div_iff₀ zero_lt_two (add_pos one_pos (weight_pos hq hp hs))]
    linarith only [hw]
  · rw [meanExcess, ← mul_div_assoc, div_le_div_iff₀ zero_lt_two hd]
    linarith only [he]

theorem eventually_active_interval (hq : 1 < q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p : ℕ, q < p → (p : ℝ) ≤ 1 / 2 * Real.log (1 / s) / s →
      1 / 2 ≤ activity q p s ∧ 1 / 8 ≤ s ^ 2 * localVariance q p s := by
  filter_upwards [self_mem_nhdsWithin, tendsto_logTilt.eventually_ge_atTop 1,
    eventually_small_step hq] with s hs hL hsmall p hp hx
  obtain ⟨ha, hm⟩ := lower_in_initial_interval hq hp hs hL hx hsmall
  have he := meanExcess_pos hq hp hs
  have hv : meanExcess q p s ^ 2 ≤ activeVariance q p s := by
    rw [pow_two, activeVariance]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (costStep_pos hq hp).le) he.le
  have hle : activeVariance q p s ≤
      activeVariance q p s + (1 - activity q p s) * activeMean q p s ^ 2 :=
    le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr (activity_lt_one hq hp hs)).le (sq_nonneg _))
  refine ⟨ha, ?_⟩
  calc
    (1 / 8 : ℝ) = 1 / 2 * (1 / 2) ^ 2 := by norm_num
    _ ≤ activity q p s * (s * meanExcess q p s) ^ 2 :=
      mul_le_mul ha (pow_le_pow_left₀ (by norm_num) hm 2) (sq_nonneg _)
        (activity_pos hq hp hs).le
    _ = s ^ 2 * (activity q p s * meanExcess q p s ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv.trans hle)
      (activity_pos hq hp hs).le) (sq_nonneg _)

private theorem count_lower (hs : 0 < s) (hL : 1 ≤ logTilt s) (N : ℕ) (hN : 4 ≤ N)
    (hu : (N : ℝ) ≤ 1 / 2 * logTilt s / s) (hl : 1 / 2 * logTilt s / s ≤ (N : ℝ) + 1) :
    Real.log 2 / (8 * s) ≤ (N.primeCounting : ℝ) := by
  have hN' : 4 ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hL' := zero_lt_one.trans_le hL
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h : logTilt s / (4 * s) ≤ (N : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hs).mp hl, hs, mul_le_mul_of_nonneg_right hN' hs.le]
  calc
    _ = logTilt s / (4 * s) * Real.log 2 / (2 * logTilt s) := by
      field_simp
      norm_num
    _ ≤ (N : ℝ) * Real.log 2 / Real.log N :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h hl2.le) hlog
        (log_le_twice_logTilt hs hL (by linarith) hu)
    _ ≤ _ := Chebyshev.pi_ge_of_four_le hN

private theorem eventually_many_small_primes (q : ℕ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.log 2 / (16 * s) ≤
      ((Nat.primesLE ⌊1 / 2 * logTilt s / s⌋₊ \ Nat.primesLE q).card : ℝ) := by
  have hx := tendsto_cutoff (show (0 : ℝ) < 1 / 2 by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsmall := tendsto_inv_nhdsGT_zero.const_mul_atTop
    (show 0 < Real.log 2 / 16 by positivity)
  filter_upwards [self_mem_nhdsWithin, tendsto_logTilt.eventually_ge_atTop 1,
    hx.eventually_ge_atTop (↑(4 : ℕ) : ℝ), hx.eventually_ge_atTop (q : ℝ),
    hsmall.eventually_ge_atTop (q.primeCounting : ℝ)] with s hs hL h4 hq hπ
  have hs' : 0 < s := hs
  have hL' := zero_lt_one.trans_le hL
  let N := ⌊1 / 2 * logTilt s / s⌋₊
  have hh := count_lower hs' hL N (Nat.le_floor h4) (Nat.floor_le (by positivity))
    (Nat.lt_floor_add_one _).le
  have hsub : Nat.primesLE q ⊆ Nat.primesLE N := Nat.primesLE_mono (Nat.le_floor hq)
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcard
  have hcard' : ((Nat.primesLE N \ Nat.primesLE q).card : ℝ) + q.primeCounting =
      N.primeCounting := by exact_mod_cast hcard
  have hq' : (q.primeCounting : ℝ) ≤ Real.log 2 / (16 * s) := hπ.trans_eq (by ring)
  have hπ' : 2 * (Real.log 2 / (16 * s)) ≤ (N.primeCounting : ℝ) := by
    rw [show 2 * (Real.log 2 / (16 * s)) = Real.log 2 / (8 * s) by ring]
    exact hh
  change Real.log 2 / (16 * s) ≤ ((Nat.primesLE N \ Nat.primesLE q).card : ℝ)
  linarith only [hcard', hq', hπ']

theorem eventually_scaledVariance_lower (hq : 1 < q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.log 2 / (128 * s) ≤ s ^ 2 * varianceCost q s := by
  filter_upwards [self_mem_nhdsWithin, tendsto_logTilt.eventually_ge_atTop 1,
    eventually_active_interval hq, eventually_many_small_primes q] with s hs hL ha hπ
  have hs' : 0 < s := hs
  have hL' := zero_lt_one.trans_le hL
  let N := ⌊1 / 2 * logTilt s / s⌋₊
  let P := Nat.primesLE N \ Nat.primesLE q
  have hN : (N : ℝ) ≤ 1 / 2 * logTilt s / s := Nat.floor_le (by positivity)
  calc
    _ = Real.log 2 / (16 * s) * (1 / 8) := by ring
    _ ≤ (P.card : ℝ) * (1 / 8) := mul_le_mul_of_nonneg_right hπ (by norm_num)
    _ = ∑ _p ∈ P, (1 / 8 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ P, s ^ 2 * (if q < p ∧ p.Prime then localVariance q p s else 0) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hpN, hpq⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hpN
      have hlt : q < p := lt_of_not_ge fun h => hpq (Nat.mem_primesLE.mpr ⟨h, hprime⟩)
      rw [ite_eq_left (And.intro hlt hprime)]
      exact (ha p hlt ((Nat.cast_le.mpr hle).trans hN)).2
    _ ≤ ∑' p : ℕ, s ^ 2 * (if q < p ∧ p.Prime then localVariance q p s else 0) := by
      apply ((summable_localVariance hq hs).mul_left (s ^ 2)).sum_le_tsum
      intro p _
      apply mul_nonneg (sq_nonneg _)
      split
      · next h => exact (localVariance_pos hq h.1 hs).le
      · exact le_rfl
    _ = _ := by rw [tsum_mul_left, varianceCost]

/-- The lower bound `1/s ≪ V` in the moment estimates. -/
theorem isBigO_one_div_scaledVariance (hq : 1 < q) :
    (fun s : ℝ => 1 / s) =O[𝓝[>] 0] fun s => s ^ 2 * deriv (deriv (logProduct q)) s := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine isBigO_iff.mpr ⟨128 / Real.log 2, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_scaledVariance_lower hq] with s hs h
  have hs' : 0 < s := hs
  rw [deriv_deriv_logProduct hq hs, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / s)]
  calc
    (1 : ℝ) / s = 128 / Real.log 2 * (Real.log 2 / (128 * s)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans (Real.le_norm_self _)) (by positivity)

/-- All three moment bounds at the saddle as the shifted cutoff `y` grows. -/
theorem moment_bounds_at_saddle (hq : 1 < q) :
    let V := fun y => saddle q y ^ 2 * deriv (deriv (logProduct q)) (saddle q y)
    let L := fun y => Real.log (1 / saddle q y)
    ((fun y => 1 / saddle q y) =O[atTop] V) ∧
      (V =O[atTop] fun y => L y ^ 2 / saddle q y) ∧
      ((fun y => scaledThirdMoment q (saddle q y)) =O[atTop] fun y => L y ^ 3 / saddle q y) :=
  ⟨(isBigO_one_div_scaledVariance hq).comp_tendsto (tendsto_saddle_atTop hq),
   (isBigO_scaledVariance hq).comp_tendsto (tendsto_saddle_atTop hq),
   (isBigO_scaledThirdMoment hq).comp_tendsto (tendsto_saddle_atTop hq)⟩

/-! ## Consequences for the scales at the cutoff

The third-order error vanishes on the frequency window of width `s^(2/5)`,
while this window in units of reciprocal standard deviation tends to infinity.
-/

private theorem tendsto_pow_logTilt {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun s : ℝ => s ^ a * logTilt s ^ k) (𝓝[>] 0) (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_logTilt.const_mul_atTop ha)).div_const (a ^ k)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he : Real.exp (-(a * logTilt s)) = s ^ a := by
    rw [Real.rpow_def_of_pos hs, logTilt, one_div, Real.log_inv]
    congr 1
    ring
  simp only [Function.comp_apply, he, mul_pow]
  field_simp

private theorem tendsto_power_of_moment_bound {g : ℝ → ℝ} {k : ℕ} {b : ℝ}
    (hg : g =O[𝓝[>] 0] fun s => Real.log (1 / s) ^ k / s) (hb : 1 < b) :
    Tendsto (fun s : ℝ => s ^ b * g s) (𝓝[>] 0) (𝓝 0) := by
  apply (isLittleO_one_iff ℝ).mp
  apply ((isBigO_refl (fun s : ℝ => s ^ b) _).mul hg).trans_isLittleO
  apply (isLittleO_one_iff ℝ).mpr
  refine (tendsto_pow_logTilt (sub_pos.mpr hb) k).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.rpow_sub_one (ne_of_gt hs), logTilt]
  ring

theorem tendsto_window_thirdMoment (hq : 1 < q) :
    Tendsto (fun s : ℝ => (s ^ (2 / 5 : ℝ)) ^ 3 * scaledThirdMoment q s) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_power_of_moment_bound (isBigO_scaledThirdMoment hq)
    (show (1 : ℝ) < 6 / 5 by norm_num)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← Real.rpow_mul_natCast (le_of_lt hs)]
  norm_num

theorem tendsto_window_sqrt_scaledVariance (hq : 1 < q) :
    Tendsto (fun s : ℝ => s ^ (2 / 5 : ℝ) * Real.sqrt (s ^ 2 * deriv (deriv (logProduct q)) s))
      (𝓝[>] 0) atTop := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < Real.log 2 / 128 := by positivity
  have h := (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 10 : ℝ) < 0)).const_mul_atTop
    (Real.sqrt_pos.mpr hc)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [self_mem_nhdsWithin, eventually_scaledVariance_lower hq] with s hs hu
  have hs' : 0 < s := hs
  have hv := mul_nonneg (sq_nonneg s) (varianceCost_pos hq hs).le
  rw [deriv_deriv_logProduct hq hs]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hv,
    ← Real.rpow_mul_natCast hs'.le, ← Real.rpow_mul_natCast hs'.le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [show -(1 / 10 : ℝ) * ↑(2 : ℕ) = 2 / 5 * ↑(2 : ℕ) - 1 by norm_num,
    Real.rpow_sub_one hs'.ne']
  ring

theorem tendsto_lyapunov_ratio (hq : 1 < q) :
    Tendsto (fun s => scaledThirdMoment q s /
      Real.sqrt (s ^ 2 * deriv (deriv (logProduct q)) s) ^ 3) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_window_thirdMoment hq).div_atTop
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (tendsto_window_sqrt_scaledVariance hq))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  simp only [Function.comp_apply, mul_pow]
  rw [mul_div_mul_left _ _ (by positivity)]

theorem isLittleO_identity_inv_sqrt_scaledVariance (hq : 1 < q) :
    (fun s : ℝ => s) =o[𝓝[>] 0]
      fun s => 1 / Real.sqrt (s ^ 2 * deriv (deriv (logProduct q)) s) := by
  have h := (tendsto_power_of_moment_bound (isBigO_scaledVariance hq) one_lt_two).sqrt
  rw [Real.sqrt_zero] at h
  refine (isLittleO_iff_tendsto' ?_).mpr (h.congr' ?_)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    have hv := deriv_deriv_logProduct_pos hq hs
    exact fun hz => (ne_of_gt (by positivity) hz).elim
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Real.rpow_two, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq (le_of_lt hs),
      div_div_eq_mul_div, div_one]

#print axioms hasProd_primeExponentWeight
#print axioms hasSum_localMass
#print axioms hasSum_meanCost_pairs
#print axioms hasSum_scaledVariance_pairs
#print axioms hasSum_scaledThirdMoment_pairs
#print axioms tendstoUniformlyOn_iteratedDeriv_logProduct
#print axioms contDiffOn_logProduct
#print axioms deriv_deriv_logProduct_pos
#print axioms existsUnique_saddle
#print axioms hasDerivAt_saddle
#print axioms saddle_strict_min
#print axioms tendsto_saddle_atTop
#print axioms moment_bounds_at_saddle
#print axioms tendsto_lyapunov_ratio
#print axioms isLittleO_identity_inv_sqrt_scaledVariance

end

end Sidep.PrimeBalance
