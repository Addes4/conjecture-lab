module

public import PrimeBalance.Euler
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Prime sums in the tilted model

Abel summation with a finite error bound, followed by consequences of the
ordinary prime number theorem for the support and the saddle scale.
-/

@[expose] public section

namespace Sidep.PrimeBalance

open Filter Asymptotics MeasureTheory
open scoped Topology

noncomputable section

/-! ## Finite Abel estimates -/

variable {a b : ℝ} {f g : ℝ → ℝ}

/-- The left endpoint is open, even when it happens to be a prime. -/
theorem abel_prime_log (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (g t) t)
    (hg : IntervalIntegrable g volume a b) :
    ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with p.Prime, f p * Real.log p =
      f b * Chebyshev.theta b - f a * Chebyshev.theta a -
        ∫ t in a..b, g t * Chebyshev.theta t := by
  let c : ℕ → ℝ := fun n => if n.Prime then Real.log n else 0
  have he (x : ℝ) : ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, c n = Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hi : IntegrableOn (deriv f) (Set.Icc a b) := by
    refine ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hg).congr_fun
      (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul c ha hab
    (fun t ht => (hd t ht).differentiableAt) hi
  simp_rw [he, ← intervalIntegral.integral_of_le hab] at h
  have heq : (∫ t in a..b, deriv f t * Chebyshev.theta t) =
      ∫ t in a..b, g t * Chebyshev.theta t := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    exact fun t ht => congrArg (· * Chebyshev.theta t) (hd t ht).deriv
  rw [heq] at h
  simpa only [c, Finset.sum_filter, mul_ite, mul_zero] using h

private theorem intervalIntegrable_mul_theta (ha : 0 ≤ a) (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => g t * Chebyshev.theta t) volume a b := by
  simp_rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hg ⊢
  exact integrableOn_mul_sum_Icc _ ha hg

private theorem abs_integral_of_constant_sign (hab : a ≤ b)
    (hsgn : (∀ t ∈ Set.Icc a b, 0 ≤ g t) ∨ (∀ t ∈ Set.Icc a b, g t ≤ 0)) :
    (∫ t in a..b, |g t|) = |∫ t in a..b, g t| := by
  rcases hsgn with h | h
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab h)]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    exact fun t ht => abs_of_nonneg (h t ht)
  · have hneg : (∫ t in a..b, g t) ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg hab fun t ht => neg_nonneg.mpr (h t ht)
    rw [abs_of_nonpos hneg, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    exact fun t ht => abs_of_nonpos (h t ht)

/-- An estimate in terms of the finite error on `[a,b]`. It applies to either
direction of monotonicity and permits the weight to change sign. -/
theorem abel_prime_log_error (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (g t) t)
    (hg : IntervalIntegrable g volume a b)
    (hsgn : (∀ t ∈ Set.Icc a b, 0 ≤ g t) ∨ (∀ t ∈ Set.Icc a b, g t ≤ 0))
    {E : ℝ} (hE : ∀ t ∈ Set.Icc a b, |Chebyshev.theta t - t| ≤ E) :
    |(∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with p.Prime, f p * Real.log p) - ∫ t in a..b, f t| ≤
      (|f a| + |f b| + |f b - f a|) * E := by
  have hd' : ∀ t ∈ Set.uIcc a b, HasDerivAt f (g t) t := by rwa [Set.uIcc_of_le hab]
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (v := fun t => t) (v' := fun _ => 1) hd' (fun t _ => hasDerivAt_id' t) hg
    intervalIntegrable_const
  simp only [mul_one] at hparts
  have ht := intervalIntegrable_mul_theta ha hab hg
  have hid : IntervalIntegrable (fun t => g t * t) volume a b :=
    hg.mul_continuousOn continuousOn_id
  have hi : |(∫ t in a..b, g t * Chebyshev.theta t) - ∫ t in a..b, g t * t| ≤
      |f b - f a| * E := by
    rw [← intervalIntegral.integral_sub ht hid]
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    calc
      _ ≤ ∫ t in a..b, |g t| * E := by
        refine intervalIntegral.integral_mono_on hab (ht.sub hid).abs (hg.abs.mul_const _) ?_
        intro t h
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (hE t h) (abs_nonneg _)
      _ = _ := by rw [intervalIntegral.integral_mul_const, abs_integral_of_constant_sign hab hsgn,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hg]
  have he (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |f x * (Chebyshev.theta x - x)| ≤ |f x| * E := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hE x hx) (abs_nonneg _)
  rw [abel_prime_log ha hab hd hg, hparts]
  have h := (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (he b ⟨hab, le_rfl⟩) (he a ⟨le_rfl, hab⟩))) hi)
  convert h using 2 <;> ring

/-- An exponentially decreasing test: neither an infinite endpoint nor
smoothness of a prime-counting function is needed. -/
theorem abel_prime_log_exp (ha : 0 ≤ a) (hab : a ≤ b) {s : ℝ} (hs : 0 < s)
    {E : ℝ} (hE : ∀ t ∈ Set.Icc a b, |Chebyshev.theta t - t| ≤ E) :
    |(∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with p.Prime, Real.exp (-s * p) * Real.log p) -
      (Real.exp (-s * a) - Real.exp (-s * b)) / s| ≤ 2 * Real.exp (-s * a) * E := by
  have hd (t : ℝ) : HasDerivAt (fun u => Real.exp (-s * u)) (Real.exp (-s * t) * -s) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-s)).exp
  have h := abel_prime_log_error ha hab (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Or.inr (fun t _ => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonpos.mpr hs.le)))
    hE
  have he : Real.exp (-s * b) ≤ Real.exp (-s * a) :=
    Real.exp_monotone (mul_le_mul_of_nonpos_left hab (by linarith))
  have hint : (∫ t in a..b, Real.exp (-s * t)) =
      (Real.exp (-s * a) - Real.exp (-s * b)) / s := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun t _ => hd t) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_mul_const] at hh
    rw [eq_div_iff hs.ne']
    linarith only [hh]
  rw [hint, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    abs_of_nonpos (sub_nonpos.mpr he)] at h
  exact h.trans_eq (by ring)

/-! ### An affine weight with two explicit terms

Write `H = log b`. Instead of dividing by `log p`, use `(2H - log p)/H²`.
Multiplication by `log p` then leaves the exact defect `((H - log p)/H)²`,
and the approximating weight has an elementary primitive.
-/

section Linear

variable {A s H t : ℝ}

private def linearWeight (A s H t : ℝ) : ℝ :=
  (A - s * t) * (2 * H - Real.log t) / H ^ 2

private def linearPrimitive (A s H t : ℝ) : ℝ :=
  t * ((A - s * t / 2) * (2 * H - Real.log t) + (A - s * t / 4)) / H ^ 2

private theorem linearWeight_deriv (A s H : ℝ) (ht : 0 < t) :
    HasDerivAt (linearWeight A s H) ((s * (1 + Real.log t - 2 * H) - A / t) / H ^ 2) t := by
  have hu := ((hasDerivAt_id' t).const_mul s).const_sub A
  have hv := (Real.hasDerivAt_log ht.ne').const_sub (2 * H)
  refine ((hu.mul hv).div_const (H ^ 2)).congr_deriv ?_
  congr 1
  field_simp
  ring

private theorem linearPrimitive_deriv (A s H : ℝ) (ht : 0 < t) :
    HasDerivAt (linearPrimitive A s H) (linearWeight A s H t) t := by
  have hx := (hasDerivAt_id' t).const_mul s
  have hu := (hx.div_const 2).const_sub A
  have hv := (Real.hasDerivAt_log ht.ne').const_sub (2 * H)
  have hw := (hx.div_const 4).const_sub A
  refine (((hasDerivAt_id' t).mul ((hu.mul hv).add hw)).div_const (H ^ 2)).congr_deriv ?_
  unfold linearWeight
  simp only [Pi.add_apply, Pi.mul_apply]
  congr 1
  field_simp
  ring

private theorem abs_affine_le (hA : 0 ≤ A) (hs : 0 ≤ s) (ht : 0 ≤ t) (htb : t ≤ b) :
    |A - s * t| ≤ A + s * b := by
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hA, abs_of_nonneg (mul_nonneg hs ht)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htb hs)

private theorem linearWeight_bound (hA : 0 ≤ A) (hs : 0 ≤ s)
    (hH : 1 ≤ Real.log b) (ht : 1 ≤ t) (htb : t ≤ b) :
    |linearWeight A s (Real.log b) t| ≤ 2 * (A + s * b) / Real.log b := by
  have hb := (zero_lt_one.trans_le ht).trans_le htb
  have hl := Real.log_le_log (zero_lt_one.trans_le ht) htb
  have hL := zero_lt_one.trans_le hH
  rw [linearWeight, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (Real.log b)),
    abs_of_nonneg (show 0 ≤ 2 * Real.log b - Real.log t by linarith)]
  refine (div_le_div_of_nonneg_right (mul_le_mul (abs_affine_le hA hs (by linarith) htb)
    (sub_le_self _ (Real.log_nonneg ht)) (by linarith) (by positivity)) (sq_nonneg _)).trans_eq ?_
  field_simp

private theorem linearPrimitive_bound (hA : 0 ≤ A) (hs : 0 ≤ s)
    (hH : 1 ≤ Real.log b) (ha : 1 ≤ a) (hab : a ≤ b) :
    |linearPrimitive A s (Real.log b) a| ≤ 3 * a * (A + s * b) := by
  have ha' := zero_lt_one.trans_le ha
  have hb := ha'.trans_le hab
  have hl := Real.log_le_log ha' hab
  have hL := zero_lt_one.trans_le hH
  have h₂ : |A - s * a / 2| ≤ A + s * b := by
    rw [mul_div_assoc]
    exact abs_affine_le hA hs (by positivity) (by linarith)
  have h₄ : |A - s * a / 4| ≤ A + s * b := by
    rw [mul_div_assoc]
    exact abs_affine_le hA hs (by positivity) (by linarith)
  have hc : |2 * Real.log b - Real.log a| ≤ 2 * Real.log b := by
    rw [abs_of_nonneg (by linarith)]
    exact sub_le_self _ (Real.log_nonneg ha)
  rw [linearPrimitive, abs_div, abs_of_nonneg (sq_nonneg (Real.log b)), abs_mul, abs_of_pos ha']
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add ((abs_mul _ _).trans_le (mul_le_mul h₂ hc (abs_nonneg _) (by positivity))) h₄))
    ha'.le) (sq_nonneg _)).trans ?_
  rw [div_le_iff₀ (sq_pos_of_ne_zero hL.ne')]
  have h : 2 * Real.log b + 1 ≤ 3 * Real.log b ^ 2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ a * (A + s * b) by positivity)]

private theorem abel_linearWeight (ha : 1 ≤ a) (hab : a ≤ b) (hH : 1 ≤ Real.log b)
    (hA : 0 ≤ A) (hs : 0 ≤ s) {E : ℝ}
    (hE : ∀ t ∈ Set.Icc a b, |Chebyshev.theta t - t| ≤ E) :
    |(∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with p.Prime, linearWeight A s (Real.log b) p * Real.log p) -
      (linearPrimitive A s (Real.log b) b - linearPrimitive A s (Real.log b) a)| ≤
        8 * (A + s * b) / Real.log b * E := by
  have ha' := zero_lt_one.trans_le ha
  let H := Real.log b
  let g := fun t => (s * (1 + Real.log t - 2 * H) - A / t) / H ^ 2
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivAt (linearWeight A s H) (g t) t :=
    linearWeight_deriv _ _ _ (ha'.trans_le ht.1)
  have hg : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht' := (ha'.trans_le ht.1).ne'
    unfold g
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hsgn (t : ℝ) (ht : t ∈ Set.Icc a b) : g t ≤ 0 := by
    have ht' := ha'.trans_le ht.1
    have hl : Real.log t ≤ H := Real.log_le_log ht' ht.2
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hs
      (by change 1 ≤ H at hH; linarith)).trans (div_nonneg hA ht'.le))
  have hf : IntervalIntegrable (linearWeight A s H) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := linearPrimitive A s H)
    (fun t ht => linearPrimitive_deriv _ _ _ (ha'.trans_le
      ((Set.uIcc_of_le hab) ▸ ht : t ∈ Set.Icc a b).1)) hf
  have h := abel_prime_log_error ha'.le hab hd hg (Or.inr hsgn) hE
  rw [hint] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_
    ((abs_nonneg _).trans (hE a ⟨le_rfl, hab⟩)))
  have h₁ := linearWeight_bound hA hs hH ha hab
  have h₂ := linearWeight_bound hA hs hH (ha.trans hab) le_rfl
  have h₃ := abs_sub (linearWeight A s H b) (linearWeight A s H a)
  refine (add_le_add (add_le_add h₁ h₂) (h₃.trans (add_le_add h₂ h₁))).trans_eq ?_
  ring

private theorem linearWeight_sum_error (ha : 1 ≤ a) (hab : a ≤ b) (hH : 1 ≤ Real.log b)
    (hA : 0 ≤ A) (hs : 0 ≤ s) :
    |(∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with p.Prime, (A - s * (p : ℝ))) -
      ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with p.Prime, linearWeight A s (Real.log b) p * Real.log p| ≤
        (⌊b⌋₊.primeCounting : ℝ) * ((A + s * b) * ((Real.log b - Real.log a) / Real.log b) ^ 2) := by
  let P := (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
  have ha' := zero_lt_one.trans_le ha
  have hb := ha'.trans_le hab
  have hL := zero_lt_one.trans_le hH
  have hsub : P ⊆ Nat.primesLE ⌊b⌋₊ := by
    intro p hp
    obtain ⟨h, hprime⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp h).2, hprime⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.primesLE_card_eq_primeCounting] at hcard
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ P, (A + s * b) * ((Real.log b - Real.log a) / Real.log b) ^ 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have h := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hp₁ : a < (p : ℝ) := (Nat.floor_lt ha'.le).mp h.1
      have hp₂ : (p : ℝ) ≤ b := (Nat.le_floor_iff hb.le).mp h.2
      have hp' := ha'.trans hp₁
      have he : (A - s * p) - linearWeight A s (Real.log b) p * Real.log p =
          (A - s * p) * ((Real.log b - Real.log p) / Real.log b) ^ 2 := by
        unfold linearWeight
        field_simp
        ring
      rw [he, abs_mul, abs_of_nonneg (sq_nonneg ((Real.log b - Real.log p) / Real.log b))]
      have ht := sub_nonneg.mpr (Real.log_le_log hp' hp₂)
      apply mul_le_mul (abs_affine_le hA hs hp'.le hp₂) _ (sq_nonneg _) (by positivity)
      exact pow_le_pow_left₀ (div_nonneg ht hL.le) (div_le_div_of_nonneg_right
        (sub_le_sub_left (Real.log_le_log ha' hp₁.le) _) hL.le) 2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

private theorem sum_affine_small_primes (ha : 1 ≤ a) (hab : a ≤ b) (hA : 0 ≤ A) (hs : 0 ≤ s) :
    |∑ p ∈ Nat.primesLE ⌊a⌋₊, (A - s * (p : ℝ))| ≤ a * (A + s * b) := by
  have ha' := zero_lt_one.trans_le ha
  have hb := ha'.trans_le hab
  have hcard : (Nat.primesLE ⌊a⌋₊).card ≤ ⌊a⌋₊ := by
    rw [Nat.primesLE_eq_filter_Ioc_zero]
    exact (Finset.card_filter_le _ _).trans (by simp)
  calc
    _ ≤ ∑ _p ∈ Nat.primesLE ⌊a⌋₊, (A + s * b) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      exact abs_affine_le hA hs (Nat.cast_nonneg _) (((Nat.le_floor_iff ha'.le).mp
        (Nat.le_of_mem_primesLE hp)).trans hab)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans (Nat.floor_le ha'.le))
        (by positivity)

/-- Two elementary main terms for the affine prime sum in Section 6.
The only prime-distribution error on the right is the actual bound `E` on
the finite interval. Taking `A = 1, s = 0` also gives the counting version. -/
theorem abel_prime_sum_linear_bound (ha : 1 ≤ a) (hab : a ≤ b) (hH : 1 ≤ Real.log b)
    (hA : 0 ≤ A) (hs : 0 ≤ s) {E : ℝ}
    (hE : ∀ t ∈ Set.Icc a b, |Chebyshev.theta t - t| ≤ E) :
    |(∑ p ∈ Nat.primesLE ⌊b⌋₊, (A - s * (p : ℝ))) -
      (b / Real.log b * (A - s * b / 2) + b / Real.log b ^ 2 * (A - s * b / 4))| ≤
        (A + s * b) * (4 * a + (⌊b⌋₊.primeCounting : ℝ) *
          ((Real.log b - Real.log a) / Real.log b) ^ 2 + 8 * E / Real.log b) := by
  have hsplit : (∑ p ∈ Nat.primesLE ⌊b⌋₊, (A - s * (p : ℝ))) =
      (∑ p ∈ Nat.primesLE ⌊a⌋₊, (A - s * (p : ℝ))) +
        ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with p.Prime, (A - s * (p : ℝ)) := by
    simp only [Nat.primesLE_eq_filter_Ioc_zero, Finset.sum_filter]
    exact (Finset.sum_Ioc_consecutive
      (fun p : ℕ => if p.Prime then A - s * (p : ℝ) else 0)
      (Nat.zero_le ⌊a⌋₊) (Nat.floor_le_floor hab)).symm
  have hL := zero_lt_one.trans_le hH
  have he : linearPrimitive A s (Real.log b) b =
      b / Real.log b * (A - s * b / 2) + b / Real.log b ^ 2 * (A - s * b / 4) := by
    unfold linearPrimitive
    field_simp
    ring
  have h₁ := sum_affine_small_primes ha hab hA hs
  have h₂ := linearWeight_sum_error ha hab hH hA hs
  have h₃ := abel_linearWeight ha hab hH hA hs hE
  have h₄ := linearPrimitive_bound hA hs hH ha hab
  have h := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)
  rw [hsplit, ← he]
  convert h using 2 <;> ring

end Linear

/-! ## A first moment of primes using only the ordinary PNT -/

theorem eventually_uniform_theta {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ t ∈ Set.Icc 0 x, |Chebyshev.theta t - t| ≤ ε * x := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp (Chebyshev.isEquivalent_theta_id.isLittleO.bound hε)
  filter_upwards [eventually_ge_atTop ((Chebyshev.theta A + A) / ε)] with x hx t ht
  rcases le_total A t with h | h
  · have hb := hA t h
    rw [Pi.sub_apply, id_eq, Real.norm_eq_abs, Real.norm_of_nonneg ht.1] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left ht.2 hε.le)
  · have hb := (div_le_iff₀ hε).mp hx
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Chebyshev.theta_nonneg _), abs_of_nonneg ht.1]
    linarith only [Chebyshev.theta_mono h, h, hb]

theorem tendsto_sum_prime_mul_log_div_sq :
    Tendsto (fun x : ℝ => (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) * Real.log p) / x ^ 2)
      atTop (𝓝 (1 / 2)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0, eventually_uniform_theta
    (show 0 < ε / 4 by positivity)] with x hx hE
  have h := abel_prime_log_error (a := 0) (b := x) le_rfl hx.le
    (f := fun u => u) (g := fun _ => 1) (fun t _ => hasDerivAt_id' t)
    intervalIntegrable_const (Or.inl (fun _ _ => zero_le_one)) hE
  rw [Nat.floor_zero, ← Nat.primesLE_eq_filter_Ioc_zero, integral_id, zero_pow (by decide),
    sub_zero, abs_zero, sub_zero, abs_of_pos hx] at h
  rw [Real.dist_eq, div_sub' (by positivity : x ^ 2 ≠ 0), abs_div, abs_of_pos (sq_pos_of_ne_zero hx.ne'),
    div_lt_iff₀ (by positivity)]
  rw [show x ^ 2 * (1 / 2) = x ^ 2 / 2 by ring]
  exact lt_of_le_of_lt h (by nlinarith only [mul_pos hε (sq_pos_of_ne_zero hx.ne')])

/-- The cost of replacing `log p` by `log x` is at most `x` times the
corresponding error in the unweighted PNT. -/
theorem tendsto_sum_primesLE_mul_log_div_sq :
    Tendsto (fun x : ℝ => (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)) * Real.log x / x ^ 2)
      atTop (𝓝 (1 / 2)) := by
  have h := tendsto_sum_prime_mul_log_div_sq
  have hu := h.add Chebyshev.isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Finset.sum_mul]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp => ?_) (sq_nonneg _)
    have hp' := Nat.prime_of_mem_primesLE hp
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hp'.pos)
      ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le hx.le))) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have herr : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) * (Real.log x - Real.log p)) ≤
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, x * (Real.log x - Real.log p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp' := Nat.prime_of_mem_primesLE hp
      have hpx := (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le hx.le)
      exact mul_le_mul_of_nonneg_right hpx
        (sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hp'.pos) hpx))
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Nat.primesLE_card_eq_primeCounting, ← Chebyshev.theta_eq_sum_primesLE] at herr
    simp_rw [mul_sub (↑(_ : ℕ) : ℝ), Finset.sum_sub_distrib, ← Finset.sum_mul] at herr
    dsimp only [id_eq]
    field_simp
    linarith only [herr]

theorem isEquivalent_sum_primesLE :
    (fun x : ℝ => ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)) ~[atTop]
      fun x => x ^ 2 / (2 * Real.log x) := by
  apply isEquivalent_of_tendsto_one
  have h := tendsto_sum_primesLE_mul_log_div_sq.mul_const 2
  rw [show (1 : ℝ) / 2 * 2 = 1 by norm_num] at h
  exact h.congr fun x => by rw [Pi.div_apply, div_div_eq_mul_div]; ring

/-! ## Moving endpoints at the support scale -/

/-- The scale `z = log(1/s) / s`; the last primes near `z` need not have
high activity. -/
def supportRadius (s : ℝ) : ℝ := Real.log (1 / s) / s

/-- Moving the upper endpoint slightly to the left makes activity uniformly
close to one while retaining asymptotically the full mass. -/
def supportCore (s : ℝ) : ℝ :=
  (Real.log (1 / s) - 3 * Real.log (Real.log (1 / s))) / s

theorem tendsto_log_one_div_nhdsGT_zero :
    Tendsto (fun s : ℝ => Real.log (1 / s)) (𝓝[>] 0) atTop := by
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

theorem tendsto_supportRadius : Tendsto supportRadius (𝓝[>] 0) atTop := by
  unfold supportRadius
  simp only [div_eq_mul_inv, one_mul]
  exact (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).atTop_mul_atTop₀
    tendsto_inv_nhdsGT_zero

private theorem tendsto_s_zero : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem tendsto_log_log_div_log_nhdsGT_zero :
    Tendsto (fun s : ℝ => Real.log (Real.log (1 / s)) / Real.log (1 / s)) (𝓝[>] 0) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_one_div_nhdsGT_zero

theorem tendsto_mul_supportRadius_div_log (a : ℝ) :
    Tendsto (fun s => s * (a * supportRadius s) / Real.log (1 / s)) (𝓝[>] 0) (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin, tendsto_log_one_div_nhdsGT_zero.eventually_gt_atTop 0]
    with s hs hL
  have hs' : 0 < s := hs
  unfold supportRadius
  field_simp

theorem tendsto_supportCore_scale :
    Tendsto (fun s => s * supportCore s / Real.log (1 / s)) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_log_log_div_log_nhdsGT_zero.const_mul 3).const_sub 1
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, tendsto_log_one_div_nhdsGT_zero.eventually_gt_atTop 0]
    with s hs hL
  have hs' : 0 < s := hs
  unfold supportCore
  field_simp

theorem tendsto_supportRadius_scale :
    Tendsto (fun s => s * supportRadius s / Real.log (1 / s)) (𝓝[>] 0) (𝓝 1) := by
  simpa only [one_mul] using tendsto_mul_supportRadius_div_log 1

variable {R : ℝ → ℝ}

theorem tendsto_support_endpoint (ha : 0 < a)
    (hR : Tendsto (fun s => s * R s / Real.log (1 / s)) (𝓝[>] 0) (𝓝 a)) :
    Tendsto R (𝓝[>] 0) atTop := by
  refine (tendsto_supportRadius.atTop_mul_pos ha hR).congr' ?_
  filter_upwards [self_mem_nhdsWithin, tendsto_log_one_div_nhdsGT_zero.eventually_gt_atTop 0]
    with s hs hL
  have hs' : 0 < s := hs
  unfold supportRadius
  field_simp

theorem tendsto_log_support_endpoint (ha : 0 < a)
    (hR : Tendsto (fun s => s * R s / Real.log (1 / s)) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun s => Real.log (R s) / Real.log (1 / s)) (𝓝[>] 0) (𝓝 1) := by
  have h := (((hR.log ha.ne').div_atTop tendsto_log_one_div_nhdsGT_zero).add
    tendsto_log_log_div_log_nhdsGT_zero).add_const 1
  rw [zero_add, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, tendsto_log_one_div_nhdsGT_zero.eventually_gt_atTop 0,
    (tendsto_support_endpoint ha hR).eventually_gt_atTop 0] with s hs hL hx
  have hs' : 0 < s := hs
  rw [Real.log_div (by positivity : s * R s ≠ 0) hL.ne', Real.log_mul hs'.ne' hx.ne']
  rw [one_div, Real.log_inv] at hL ⊢
  have hl : Real.log s ≠ 0 := by linarith
  field_simp
  ring

theorem tendsto_primeCounting_support (ha : 0 < a)
    (hR : Tendsto (fun s => s * R s / Real.log (1 / s)) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun s => s * (⌊R s⌋₊.primeCounting : ℝ)) (𝓝[>] 0) (𝓝 a) := by
  have hx := tendsto_support_endpoint ha hR
  have hp := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 1] with x h using
      div_ne_zero (zero_lt_one.trans h).ne' (Real.log_pos h).ne')).mp Nat.isEquivalent_primeCounting
  have h := (hp.comp hx).mul (hR.div (tendsto_log_support_endpoint ha hR) one_ne_zero)
  rw [div_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 1, tendsto_log_one_div_nhdsGT_zero.eventually_gt_atTop 0]
    with s hR' hL
  have hx' := zero_lt_one.trans hR'
  have hl := Real.log_pos hR'
  simp only [Function.comp_apply, Pi.div_apply]
  field_simp

theorem tendsto_sum_primesLE_support (ha : 0 < a)
    (hR : Tendsto (fun s => s * R s / Real.log (1 / s)) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun s => s * ∑ p ∈ Nat.primesLE ⌊R s⌋₊, (p : ℝ) / supportRadius s)
      (𝓝[>] 0) (𝓝 (a ^ 2 / 2)) := by
  have hx := tendsto_support_endpoint ha hR
  have h := ((tendsto_sum_primesLE_mul_log_div_sq.comp hx).mul (hR.pow 2)).div
    (tendsto_log_support_endpoint ha hR) one_ne_zero
  rw [div_one, show (1 : ℝ) / 2 * a ^ 2 = a ^ 2 / 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hx.eventually_gt_atTop 1,
    tendsto_log_one_div_nhdsGT_zero.eventually_gt_atTop 0] with s hs hR' hL
  have hs' : 0 < s := hs
  have hx' := zero_lt_one.trans hR'
  have hl := Real.log_pos hR'
  simp only [Function.comp_apply, Pi.div_apply, ← Finset.sum_div, supportRadius]
  field_simp

/-- PNT mass in `(a z, b z]`, on the natural `1/s` scale. -/
theorem tendsto_support_interval_card (ha : 0 < a) (hab : a < b) :
    Tendsto (fun s => s * ((Nat.primesLE ⌊b * supportRadius s⌋₊ \
      Nat.primesLE ⌊a * supportRadius s⌋₊).card : ℝ)) (𝓝[>] 0) (𝓝 (b - a)) := by
  have h := (tendsto_primeCounting_support (ha.trans hab)
    (tendsto_mul_supportRadius_div_log b)).sub
    (tendsto_primeCounting_support ha (tendsto_mul_supportRadius_div_log a))
  refine h.congr' ?_
  filter_upwards [tendsto_supportRadius.eventually_gt_atTop 0] with s hz
  have hsub := Nat.primesLE_mono (Nat.floor_le_floor (mul_le_mul_of_nonneg_right hab.le hz.le))
  have he := Finset.card_sdiff_add_card_eq_card hsub
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at he
  have he' := congrArg Nat.cast (α := ℕ) (β := ℝ) he
  rw [Nat.cast_add] at he'
  rw [← he', mul_add, add_sub_cancel_right]

/-- The closed interval of Section 3 differs by at most one prime. -/
theorem tendsto_support_closed_interval_card (ha : 0 < a) (hab : a < b) :
    Tendsto (fun s => s * (((Nat.primesLE ⌊b * supportRadius s⌋₊).filter
      (fun p : ℕ => a * supportRadius s ≤ (p : ℝ))).card : ℝ)) (𝓝[>] 0) (𝓝 (b - a)) := by
  have h := tendsto_support_interval_card ha hab
  have hu := h.add tendsto_s_zero
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card ?_)) (le_of_lt hs)
    intro p hp
    obtain ⟨hpb, hpa⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_filter.mpr ⟨hpb, le_of_not_gt fun hlt =>
      hpa (Nat.mem_primesLE.mpr ⟨Nat.le_floor hlt.le, Nat.prime_of_mem_primesLE hpb⟩)⟩
  · filter_upwards [self_mem_nhdsWithin, tendsto_supportRadius.eventually_gt_atTop 0]
      with s hs hz
    let P := Nat.primesLE ⌊b * supportRadius s⌋₊
    let Q := P \ Nat.primesLE ⌊a * supportRadius s⌋₊
    have hsub : P.filter (fun p : ℕ => a * supportRadius s ≤ (p : ℝ)) ⊆
        insert ⌊a * supportRadius s⌋₊ Q := by
      intro p hp
      obtain ⟨hpb, hpa⟩ := Finset.mem_filter.mp hp
      rcases hpa.eq_or_lt with h | h
      · exact Finset.mem_insert.mpr (Or.inl (by rw [h, Nat.floor_natCast]))
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hpb, fun h' => ?_⟩))
        exact h.not_ge ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE h')).trans
          (Nat.floor_le (by positivity)))
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    change s * _ ≤ s * (Q.card : ℝ) + s
    rw [← mul_add_one]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (le_of_lt hs)

/-! ## Uniform estimates for the inclusion probabilities -/

variable {q p : ℕ} {s : ℝ}

theorem exp_neg_log_one_div (hs : 0 < s) : Real.exp (-Real.log (1 / s)) = s := by
  rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

theorem tendsto_mul_log_one_div_nhdsGT_zero :
    Tendsto (fun s : ℝ => s * Real.log (1 / s)) (𝓝[>] 0) (𝓝 0) := by
  refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    tendsto_log_one_div_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Function.comp_apply, pow_one, exp_neg_log_one_div hs, mul_comm]

theorem supportCore_le_radius (hs : 0 < s) (hL : 1 ≤ Real.log (1 / s)) :
    supportCore s ≤ supportRadius s :=
  div_le_div_of_nonneg_right
    (sub_le_self _ (mul_nonneg (by norm_num) (Real.log_nonneg hL))) hs.le

theorem costStep_le_supportRadius (hq : 1 < q) (hp : q < p) (hs : 0 < s)
    (hL : 0 < Real.log (1 / s)) (hx : (p : ℝ) ≤ supportRadius s) :
    costStep q p ≤ 2 * Real.log (1 / s) / Real.log q := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos hq').le
  refine (Real.log_le_log (by positivity) ((div_le_self (by positivity) hq'.le).trans hx)).trans ?_
  rw [supportRadius, div_eq_mul_one_div (Real.log _), Real.log_mul hL.ne' (by positivity)]
  linarith only [Real.log_le_self hL.le]

theorem tendsto_support_defect (q : ℕ) :
    Tendsto (fun s : ℝ => (4 / Real.log q) / Real.log (1 / s) ^ 2) (𝓝[>] 0) (𝓝 0) :=
  ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_log_one_div_nhdsGT_zero).const_div_atTop _

/-- Below `(L - 3 log L) / s`, replacing `log(1+w)` by `log w`
costs at most `1/w = O(1/L²)` per prime. -/
theorem eventually_inv_weight_supportCore (hq : 1 < q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p : ℕ, q < p → (p : ℝ) ≤ supportCore s →
      (weight q p s)⁻¹ ≤ (4 / Real.log q) / Real.log (1 / s) ^ 2 := by
  have hc : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  filter_upwards [self_mem_nhdsWithin, tendsto_log_one_div_nhdsGT_zero.eventually_ge_atTop 1,
    tendsto_mul_log_one_div_nhdsGT_zero.eventually_le_const (half_pos hc)]
    with s hs hL hsmall p hp hx
  have hs' : 0 < s := hs
  have hL' := zero_lt_one.trans_le hL
  have ha := costStep_le_supportRadius hq hp hs' hL' (hx.trans (supportCore_le_radius hs' hL))
  have hstep := mul_pos hs' (costStep_pos hq hp)
  have hstep' : s * costStep q p ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ha hs'.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hc]
    linarith only [hsmall]
  have hu := Real.abs_exp_sub_one_le ((abs_of_pos hstep).trans_le hstep')
  rw [abs_of_pos (weight_den_pos hq hp hs'), abs_of_pos hstep] at hu
  have hd : Real.exp (s * costStep q p) - 1 ≤ 4 * (s * Real.log (1 / s)) / Real.log q := by
    refine hu.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hs'.le)
      zero_le_two).trans_eq ?_)
    ring
  have hn : s * Real.log (1 / s) ^ 3 ≤ Real.exp (-(s * ((p : ℝ) - 1))) := by
    calc
      _ = Real.exp (-Real.log (1 / s) + 3 * Real.log (Real.log (1 / s))) := by
        rw [Real.exp_add, exp_neg_log_one_div hs',
          show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hL']
      _ ≤ _ := by
        apply Real.exp_monotone
        linarith only [hs', (le_div_iff₀ hs').mp hx]
  rw [weight, inv_div]
  refine (div_le_div₀ (by positivity) hd (by positivity) hn).trans_eq ?_
  field_simp

theorem eventually_activity_supportCore (hq : 1 < q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p : ℕ, q < p → (p : ℝ) ≤ supportCore s →
      1 - (4 / Real.log q) / Real.log (1 / s) ^ 2 ≤ activity q p s := by
  filter_upwards [self_mem_nhdsWithin, eventually_inv_weight_supportCore hq]
    with s hs h p hp hx
  have hw := weight_pos hq hp hs
  have he : 1 - activity q p s = (1 + weight q p s)⁻¹ := by
    rw [activity]
    field_simp
    ring
  rw [sub_le_comm, he]
  exact (inv_anti₀ hw (le_add_of_nonneg_left zero_le_one)).trans (h p hp hx)

theorem weight_le_above_supportRadius (hq : 1 < q) (hp : q < p) (hs : 0 < s) (hs1 : s ≤ 1)
    (hL : 1 ≤ Real.log (1 / s)) (hcL : 2 * Real.log q ≤ Real.log (1 / s))
    (hx : supportRadius s ≤ (p : ℝ)) :
    weight q p s ≤ (2 * Real.log q * Real.exp 1) / (s * Real.log (1 / s)) *
      Real.exp (-(s * p)) := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hc := Real.log_pos hq'
  have hL' := zero_lt_one.trans_le hL
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlog : Real.log (1 / s) ≤ Real.log p :=
    Real.log_le_log (by positivity) ((div_le_div_of_nonneg_right hL hs.le).trans hx)
  have hl : Real.log (1 / s) / (2 * Real.log q) ≤ costStep q p := by
    rw [costStep, Real.log_div hp'.ne' (by positivity), div_le_div_iff₀ (by positivity) hc]
    nlinarith only [mul_le_mul_of_nonneg_right hlog hc.le, mul_le_mul_of_nonneg_right hcL hc.le]
  have hd : s * (Real.log (1 / s) / (2 * Real.log q)) ≤ Real.exp (s * costStep q p) - 1 :=
    (mul_le_mul_of_nonneg_left hl hs.le).trans (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))
  have hn : Real.exp (-(s * ((p : ℝ) - 1))) ≤ Real.exp 1 * Real.exp (-(s * p)) := by
    rw [← Real.exp_add]
    exact Real.exp_monotone (by linarith only [hs1])
  exact (div_le_div₀ (by positivity) hn (by positivity) hd).trans_eq (by field_simp)

/-! ## Tail summation

For `p = ⌊z⌋ + 1 + i` the bound gains `exp(-s z) = s` and
`p / z ≤ 2 + s i`. Summing these bounds over integers also controls the
tail with a prime weight. No information on primes in short intervals is used.
-/

private theorem geometric_linear_bound (hs : 0 < s) (hs1 : s ≤ 1) :
    s * (2 * (1 - Real.exp (-s))⁻¹ + s * (Real.exp (-s) / (1 - Real.exp (-s)) ^ 2)) ≤ 8 := by
  have hr := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hd := sub_pos.mpr hr
  have h : s / (1 - Real.exp (-s)) ≤ 2 := by
    rw [div_le_iff₀ hd]
    have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp s) (Real.exp_pos (-s)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h'
    linarith only [h', mul_le_mul_of_nonneg_right hs1 hd.le]
  have h2 := pow_le_pow_left₀ (div_nonneg hs.le hd.le) h 2
  calc
    _ = 2 * (s / (1 - Real.exp (-s))) +
        (s / (1 - Real.exp (-s))) ^ 2 * Real.exp (-s) := by field_simp
    _ ≤ 2 * 2 + 2 ^ 2 * (1 : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left h zero_le_two)
        (mul_le_mul h2 hr.le (Real.exp_pos _).le (by norm_num))
    _ = _ := by norm_num

private theorem tail_index_le (hs : 0 < s) (hs1 : s ≤ 1) (hL : 1 ≤ Real.log (1 / s))
    {N : ℕ} (hN : (N : ℝ) ≤ supportRadius s + 1) (i : ℕ) :
    (↑(i + N) : ℝ) / supportRadius s ≤ 2 + s * i := by
  have hz : 1 ≤ supportRadius s := (one_le_div hs).mpr (hs1.trans hL)
  have hsz : 1 ≤ s * supportRadius s := by
    rw [supportRadius, mul_div_cancel₀ _ hs.ne']
    exact hL
  rw [div_le_iff₀ (zero_lt_one.trans_le hz), Nat.cast_add]
  linarith only [hN, hz, mul_le_mul_of_nonneg_right hsz (Nat.cast_nonneg (α := ℝ) i)]

private theorem tail_weight_le (hq : 1 < q) (hs : 0 < s) (hs1 : s ≤ 1)
    (hL : 1 ≤ Real.log (1 / s)) (hcL : 2 * Real.log q ≤ Real.log (1 / s))
    {N : ℕ} (hN : supportRadius s ≤ (N : ℝ)) (i : ℕ) (hp : q < i + N) :
    weight q (i + N) s ≤ (2 * Real.log q * Real.exp 1) / Real.log (1 / s) *
      Real.exp (-s) ^ i := by
  have hc : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hL' := zero_lt_one.trans_le hL
  have hN' := (div_le_iff₀ hs).mp hN
  have hp' : supportRadius s ≤ (↑(i + N) : ℝ) :=
    hN.trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have he : Real.exp (-(s * (↑(i + N) : ℝ))) ≤ s * Real.exp (-s) ^ i := by
    calc
      _ ≤ Real.exp (-Real.log (1 / s) + i * (-s)) := by
        apply Real.exp_monotone
        rw [Nat.cast_add]
        linarith only [hN']
      _ = _ := by rw [Real.exp_add, exp_neg_log_one_div hs, Real.exp_nat_mul]
  refine (weight_le_above_supportRadius hq hp hs hs1 hL hcL hp').trans ?_
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by field_simp)

/-- Scaled tail bound for any summable sequence dominated beyond `z` by
`w_p * p/z` on primes above `q` and zero otherwise. -/
theorem support_tail_le (hq : 1 < q) (hs : 0 < s) (hs1 : s ≤ 1)
    (hL : 1 ≤ Real.log (1 / s)) (hcL : 2 * Real.log q ≤ Real.log (1 / s))
    {F : ℕ → ℝ} (hF : Summable F)
    (hu : ∀ p : ℕ, supportRadius s < p →
      F p ≤ if q < p ∧ p.Prime then weight q p s * ((p : ℝ) / supportRadius s) else 0) :
    s * (∑' i : ℕ, F (i + (⌊supportRadius s⌋₊ + 1))) ≤
      8 * (2 * Real.log q * Real.exp 1) / Real.log (1 / s) := by
  have hL' := zero_lt_one.trans_le hL
  have hc : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hz : 0 < supportRadius s := div_pos hL' hs
  let A := 2 * Real.log q * Real.exp 1 / Real.log (1 / s)
  let N := ⌊supportRadius s⌋₊ + 1
  have hA : 0 < A := by unfold A; positivity
  have hN : supportRadius s < (N : ℝ) := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (supportRadius s)
  have hN' : (N : ℝ) ≤ supportRadius s + 1 := by
    rw [show N = ⌊supportRadius s⌋₊ + 1 from rfl, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le hz.le) 1
  have hr := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hnorm : ‖Real.exp (-s)‖ < 1 := by rwa [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsum := (((hasSum_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left 2).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left s)).mul_right A
  have htail := (summable_nat_add_iff N).mpr hF
  refine (mul_le_mul_of_nonneg_left (htail.tsum_le_tsum ?_ hsum.summable) hs.le).trans ?_
  · intro i
    refine (hu (i + N) (hN.trans_le (Nat.cast_le.mpr (Nat.le_add_left _ _)))).trans ?_
    split
    · next h =>
      have hw := tail_weight_le hq hs hs1 hL hcL hN.le i h.1
      have hi := tail_index_le hs hs1 hL hN' i
      refine (mul_le_mul hw hi (by positivity) (by positivity)).trans_eq ?_
      unfold A
      ring
    · positivity
  · rw [hsum.tsum_eq, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (geometric_linear_bound hs hs1) hA.le).trans_eq
      (by unfold A; ring)

/-! ## Transferring the two prime moment estimates to the actual weights -/

private def supportTerm (q : ℕ) (s : ℝ) (u : ℕ → ℝ) (p : ℕ) : ℝ :=
  if q < p ∧ p.Prime then activity q p s * u p else 0

private theorem support_lower (hq : 1 < q) (hs : 0 < s) (hcore : (q : ℝ) ≤ supportCore s)
    (ha : ∀ p : ℕ, q < p → (p : ℝ) ≤ supportCore s →
      1 - (4 / Real.log q) / Real.log (1 / s) ^ 2 ≤ activity q p s)
    {u : ℕ → ℝ} (hu : ∀ p, 0 ≤ u p) (hF : Summable (supportTerm q s u)) :
    (1 - (4 / Real.log q) / Real.log (1 / s) ^ 2) *
      (s * ∑ p ∈ Nat.primesLE ⌊supportCore s⌋₊, u p - s * ∑ p ∈ Nat.primesLE q, u p) ≤
        s * ∑' p, supportTerm q s u p := by
  have hsub := Nat.primesLE_mono (Nat.le_floor hcore)
  have hcore' : 0 ≤ supportCore s := (Nat.cast_nonneg q).trans hcore
  rw [← mul_sub, ← Finset.sum_sdiff_eq_sub hsub, mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum ?_) (hF.sum_le_tsum _ ?_)) hs.le
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp h1
    have hpq : q < p := lt_of_not_ge fun h => h2 (Nat.mem_primesLE.mpr ⟨h, hprime⟩)
    rw [supportTerm, ite_eq_left (And.intro hpq hprime)]
    exact mul_le_mul_of_nonneg_right (ha p hpq ((Nat.le_floor_iff hcore').mp hle)) (hu p)
  · intro p _
    unfold supportTerm
    split
    · next h => exact mul_nonneg (activity_pos hq h.1 hs).le (hu p)
    · exact le_rfl

private theorem support_upper (hq : 1 < q) (hs : 0 < s) (hs1 : s ≤ 1)
    (hL : 1 ≤ Real.log (1 / s)) (hcL : 2 * Real.log q ≤ Real.log (1 / s))
    {u : ℕ → ℝ} (hu : ∀ p, 0 ≤ u p)
    (hu' : ∀ p : ℕ, supportRadius s < p → u p ≤ (p : ℝ) / supportRadius s)
    (hF : Summable (supportTerm q s u)) :
    s * (∑' p, supportTerm q s u p) ≤ s * (∑ p ∈ Nat.primesLE ⌊supportRadius s⌋₊, u p) +
      8 * (2 * Real.log q * Real.exp 1) / Real.log (1 / s) := by
  rw [← hF.sum_add_tsum_nat_add (⌊supportRadius s⌋₊ + 1), mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hs.le)
    (support_tail_le hq hs hs1 hL hcL hF ?_)
  · rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases h : q < p ∧ p.Prime
    · rw [supportTerm, ite_eq_left h, ite_eq_left h.2]
      exact mul_le_of_le_one_left (hu p) (activity_lt_one hq h.1 hs).le
    · rw [supportTerm, ite_eq_right h]
      exact ite_nonneg (hu p) le_rfl
  · intro p hp
    unfold supportTerm
    split
    · next h =>
      exact mul_le_mul (activity_le_weight hq h.1 hs) (hu' p hp) (hu p) (weight_pos hq h.1 hs).le
    · exact le_rfl

private theorem tendsto_support_transfer (hq : 1 < q) {u : ℝ → ℕ → ℝ}
    (hF : ∀ s, 0 < s → Summable (supportTerm q s (u s)))
    (hu : ∀ s, 0 < supportRadius s → ∀ p, 0 ≤ u s p)
    (hu' : ∀ s, 0 < supportRadius s → ∀ p : ℕ, supportRadius s < p →
      u s p ≤ (p : ℝ) / supportRadius s)
    (hfixed : Tendsto (fun s => s * ∑ p ∈ Nat.primesLE q, u s p) (𝓝[>] 0) (𝓝 0))
    (hcore : Tendsto (fun s => s * ∑ p ∈ Nat.primesLE ⌊supportCore s⌋₊, u s p)
      (𝓝[>] 0) (𝓝 a))
    (hfull : Tendsto (fun s => s * ∑ p ∈ Nat.primesLE ⌊supportRadius s⌋₊, u s p)
      (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun s => s * ∑' p, supportTerm q s (u s) p) (𝓝[>] 0) (𝓝 a) := by
  have hl := ((tendsto_support_defect q).const_sub 1).mul (hcore.sub hfixed)
  rw [sub_zero, sub_zero, one_mul] at hl
  have hh := hfull.add (tendsto_log_one_div_nhdsGT_zero.const_div_atTop
    (8 * (2 * Real.log q * Real.exp 1)))
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, tendsto_supportRadius.eventually_gt_atTop 0,
      (tendsto_support_endpoint one_pos tendsto_supportCore_scale).eventually_ge_atTop (q : ℝ),
      eventually_activity_supportCore hq] with s hs hz hc hact
    exact support_lower hq hs hc hact (hu s hz) (hF s hs)
  · filter_upwards [self_mem_nhdsWithin, tendsto_supportRadius.eventually_gt_atTop 0,
      tendsto_s_zero.eventually_le_const zero_lt_one,
      tendsto_log_one_div_nhdsGT_zero.eventually_ge_atTop 1,
      tendsto_log_one_div_nhdsGT_zero.eventually_ge_atTop (2 * Real.log q)]
        with s hs hz hs1 hL hcL
    exact support_upper hq hs hs1 hL hcL (hu s hz) (hu' s hz) (hF s hs)

def meanSupportSize (q : ℕ) (s : ℝ) : ℝ :=
  ∑' p : ℕ, if q < p ∧ p.Prime then activity q p s else 0

def meanSupportSum (q : ℕ) (s : ℝ) : ℝ :=
  ∑' p : ℕ, if q < p ∧ p.Prime then activity q p s * (p : ℝ) else 0

def meanEntryCost (q : ℕ) (s : ℝ) : ℝ :=
  ∑' p : ℕ, if q < p ∧ p.Prime then ((p : ℝ) - 1) * activity q p s else 0

theorem tendsto_scaled_meanSupportSize (hq : 1 < q) :
    Tendsto (fun s => s * meanSupportSize q s) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_support_transfer hq (a := 1) (u := fun _ _ => 1)
    (fun _ hs => by
      unfold supportTerm
      simpa only [mul_one] using summable_activity hq hs)
    (fun _ _ _ => zero_le_one) (fun _ hz _ hp => (one_le_div hz).mpr hp.le)
    (by simpa using tendsto_s_zero.mul_const (q.primeCounting : ℝ))
    (by simpa using tendsto_primeCounting_support one_pos tendsto_supportCore_scale)
    (by simpa using tendsto_primeCounting_support one_pos tendsto_supportRadius_scale)
  simpa only [supportTerm, mul_one, meanSupportSize] using h

theorem summable_activity_mul_prime (hq : 1 < q) (hs : 0 < s) :
    Summable (fun p : ℕ => if q < p ∧ p.Prime then activity q p s * (p : ℝ) else 0) := by
  apply (summable_weight_mul_pow hq hs 1).of_nonneg_of_le
  · intro p
    split
    · next hp => exact mul_nonneg (activity_pos hq hp.1 hs).le (Nat.cast_nonneg p)
    · exact le_rfl
  · intro p
    rw [pow_one]
    split
    · next hp => exact mul_le_mul_of_nonneg_right (activity_le_weight hq hp.1 hs) (Nat.cast_nonneg p)
    · exact le_rfl

theorem tendsto_scaled_meanSupportSum (hq : 1 < q) :
    Tendsto (fun s => s ^ 2 * meanSupportSum q s / Real.log (1 / s)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  let u : ℝ → ℕ → ℝ := fun s p => (p : ℝ) / supportRadius s
  have heq (s : ℝ) (p : ℕ) : supportTerm q s (u s) p =
      (if q < p ∧ p.Prime then activity q p s * (p : ℝ) else 0) / supportRadius s := by
    unfold supportTerm u
    split <;> simp [mul_div_assoc]
  have hfixed : Tendsto (fun s => s * ∑ p ∈ Nat.primesLE q, u s p) (𝓝[>] 0) (𝓝 0) := by
    simp only [u, ← Finset.sum_div, ← mul_div_assoc]
    exact (tendsto_s_zero.mul_const _).div_atTop tendsto_supportRadius
  have h := tendsto_support_transfer hq (a := 1 / 2) (u := u)
    (fun s hs => ((summable_activity_mul_prime hq hs).div_const _).congr fun p => (heq s p).symm)
    (fun _ hz _ => div_nonneg (Nat.cast_nonneg _) hz.le)
    (fun _ _ _ _ => le_rfl) hfixed
    (by simpa only [one_pow] using tendsto_sum_primesLE_support one_pos tendsto_supportCore_scale)
    (by simpa only [one_pow] using tendsto_sum_primesLE_support one_pos tendsto_supportRadius_scale)
  refine h.congr fun s => ?_
  simp_rw [heq]
  rw [tsum_div_const, meanSupportSum, supportRadius, div_div_eq_mul_div]
  ring

theorem hasSum_meanEntryCost (hq : 1 < q) (hs : 0 < s) :
    HasSum (fun p : ℕ => if q < p ∧ p.Prime then ((p : ℝ) - 1) * activity q p s else 0)
      (meanSupportSum q s - meanSupportSize q s) := by
  refine ((summable_activity_mul_prime hq hs).hasSum.sub
    (summable_activity hq hs).hasSum).congr_fun fun p => ?_
  split <;> ring

theorem meanEntryCost_eq (hq : 1 < q) (hs : 0 < s) :
    meanEntryCost q s = meanSupportSum q s - meanSupportSize q s :=
  (hasSum_meanEntryCost hq hs).tsum_eq

theorem tendsto_scaled_meanEntryCost (hq : 1 < q) :
    Tendsto (fun s => s ^ 2 * meanEntryCost q s / Real.log (1 / s))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h := (tendsto_scaled_meanSupportSum hq).sub
    ((tendsto_s_zero.mul (tendsto_scaled_meanSupportSize hq)).div_atTop
      tendsto_log_one_div_nhdsGT_zero)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [meanEntryCost_eq hq hs]
  ring

private theorem isEquivalent_of_half_scale {F : ℝ → ℝ}
    (h : Tendsto (fun s => s ^ 2 * F s / Real.log (1 / s)) (𝓝[>] 0) (𝓝 (1 / 2))) :
    F ~[𝓝[>] 0] fun s => Real.log (1 / s) / (2 * s ^ 2) := by
  apply isEquivalent_of_tendsto_one
  have h' := h.mul_const 2
  rw [show (1 : ℝ) / 2 * 2 = 1 by norm_num] at h'
  exact h'.congr fun s => by rw [Pi.div_apply, div_div_eq_mul_div]; ring

theorem isEquivalent_meanSupportSize (hq : 1 < q) :
    meanSupportSize q ~[𝓝[>] 0] fun s => 1 / s := by
  apply isEquivalent_of_tendsto_one
  exact (tendsto_scaled_meanSupportSize hq).congr fun s => by
    rw [Pi.div_apply, div_div_eq_mul_div, div_one, mul_comm]

theorem isEquivalent_meanEntryCost (hq : 1 < q) :
    meanEntryCost q ~[𝓝[>] 0] fun s => Real.log (1 / s) / (2 * s ^ 2) :=
  isEquivalent_of_half_scale (tendsto_scaled_meanEntryCost hq)

/-- Both equivalents of equation (7), for every fixed base `q > 1`. -/
theorem support_estimates (hq : 1 < q) :
    ((fun s => ∑' p : ℕ, if q < p ∧ p.Prime then activity q p s else 0) ~[𝓝[>] 0]
      fun s => 1 / s) ∧
    ((fun s => ∑' p : ℕ, if q < p ∧ p.Prime then ((p : ℝ) - 1) * activity q p s else 0)
      ~[𝓝[>] 0] fun s => Real.log (1 / s) / (2 * s ^ 2)) :=
  ⟨isEquivalent_meanSupportSize hq, isEquivalent_meanEntryCost hq⟩

/-! ## The mean cost and saddle scale -/

/-- The extra cost of the copies can be estimated on the whole half-line:
`log p ≤ log(1/s) + sp`. -/
theorem costStep_le_log_add (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    costStep q p ≤ (Real.log (1 / s) + s * p) / Real.log q := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos hq').le
  refine (Real.log_le_log (by positivity) (div_le_self hp'.le hq'.le)).trans ?_
  have h := Real.log_le_self (show 0 ≤ s * p by positivity)
  rw [Real.log_mul hs.ne' hp'.ne'] at h
  rw [one_div, Real.log_inv]
  linarith only [h]

private theorem localMean_upper (hq : 1 < q) (hp : q < p) (hs : 0 < s) :
    localMean q p s ≤ (1 + s / Real.log q) * (activity q p s * p) +
      (Real.log (1 / s) / Real.log q + 1 / s) * activity q p s := by
  have ha : activeMean q p s ≤ (1 + s / Real.log q) * p +
      (Real.log (1 / s) / Real.log q + 1 / s) := by
    unfold activeMean
    refine (add_le_add (add_le_add (sub_le_self _ zero_le_one)
      (costStep_le_log_add hq hp hs)) (meanExcess_le hq hp hs)).trans_eq ?_
    ring
  exact (mul_le_mul_of_nonneg_left ha (activity_pos hq hp hs).le).trans_eq (by ring)

theorem meanEntryCost_le_meanCost (hq : 1 < q) (hs : 0 < s) :
    meanEntryCost q s ≤ meanCost q s := by
  refine (hasSum_meanEntryCost hq hs).summable.tsum_le_tsum ?_ (summable_localMean hq hs)
  intro p
  split
  · next h =>
    rw [localMean, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (activity_pos hq h.1 hs).le
    exact (le_add_of_nonneg_right (costStep_pos hq h.1).le).trans
      (le_add_of_nonneg_right (meanExcess_pos hq h.1 hs).le)
  · exact le_rfl

theorem meanCost_le_support (hq : 1 < q) (hs : 0 < s) :
    meanCost q s ≤ (1 + s / Real.log q) * meanSupportSum q s +
      (Real.log (1 / s) / Real.log q + 1 / s) * meanSupportSize q s := by
  let A := 1 + s / Real.log q
  let B := Real.log (1 / s) / Real.log q + 1 / s
  have hp := (summable_activity_mul_prime hq hs).mul_left A
  have hh := (summable_activity hq hs).mul_left B
  rw [meanSupportSum, meanSupportSize, ← tsum_mul_left, ← tsum_mul_left, ← hp.tsum_add hh]
  refine (summable_localMean hq hs).tsum_le_tsum ?_ (hp.add hh)
  intro p
  split
  · next h => exact localMean_upper hq h.1 hs
  · simp

theorem tendsto_scaled_meanCost (hq : 1 < q) :
    Tendsto (fun s => s ^ 2 * meanCost q s / Real.log (1 / s))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hlin := tendsto_s_zero.div_const (Real.log q)
  have hu := ((hlin.const_add 1).mul (tendsto_scaled_meanSupportSum hq)).add
    ((hlin.add (tendsto_log_one_div_nhdsGT_zero.const_div_atTop 1)).mul
      (tendsto_scaled_meanSupportSize hq))
  simp only [zero_div, add_zero, one_mul, mul_one] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_scaled_meanEntryCost hq) hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, tendsto_log_one_div_nhdsGT_zero.eventually_gt_atTop 0]
      with s hs hL
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (meanEntryCost_le_meanCost hq hs) (sq_nonneg s)) hL.le
  · filter_upwards [self_mem_nhdsWithin, tendsto_log_one_div_nhdsGT_zero.eventually_gt_atTop 0]
      with s hs hL
    have hs' : 0 < s := hs
    have hc : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (meanCost_le_support hq hs')
      (sq_nonneg s)) hL.le).trans_eq ?_
    field_simp

theorem isEquivalent_meanCost (hq : 1 < q) :
    meanCost q ~[𝓝[>] 0] fun s => Real.log (1 / s) / (2 * s ^ 2) :=
  isEquivalent_of_half_scale (tendsto_scaled_meanCost hq)

theorem tendsto_scaled_saddle (hq : 1 < q) :
    Tendsto (fun y => saddle q y ^ 2 * y / Real.log (1 / saddle q y))
      atTop (𝓝 (1 / 2)) := by
  refine ((tendsto_scaled_meanCost hq).comp (tendsto_saddle_atTop hq)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [Function.comp_apply, meanCost_saddle hq hy]

theorem tendsto_log_saddle_atTop (hq : 1 < q) :
    Tendsto (fun y => Real.log (1 / saddle q y)) atTop atTop :=
  tendsto_log_one_div_nhdsGT_zero.comp (tendsto_saddle_atTop hq)

theorem isEquivalent_saddle_cutoff (hq : 1 < q) :
    (fun y : ℝ => y) ~[atTop] fun y => Real.log (1 / saddle q y) / (2 * saddle q y ^ 2) := by
  refine ((isEquivalent_meanCost hq).comp_tendsto (tendsto_saddle_atTop hq)).congr_left ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  exact meanCost_saddle hq hy

/-- A constant translation of `y` accommodates either the shifted saddle
cutoff or the original logarithmic size `t = y + q - 1`. -/
theorem tendsto_scaled_saddle_add (hq : 1 < q) (d : ℝ) :
    Tendsto (fun y => saddle q y ^ 2 * (y + d) / Real.log (1 / saddle q y))
      atTop (𝓝 (1 / 2)) := by
  have hs := tendsto_s_zero.comp (tendsto_saddle_atTop hq)
  have h := (tendsto_scaled_saddle hq).add (((hs.pow 2).mul_const d).div_atTop
    (tendsto_log_saddle_atTop hq))
  rw [add_zero] at h
  exact h.congr fun y => by simp only [Function.comp_apply]; ring

theorem tendsto_log_add_div_log_saddle (hq : 1 < q) (d : ℝ) :
    Tendsto (fun y => Real.log (y + d) / Real.log (1 / saddle q y)) atTop (𝓝 2) := by
  have hL := tendsto_log_saddle_atTop hq
  have h := ((((tendsto_scaled_saddle_add hq d).log (by norm_num)).div_atTop hL).add
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL)).add_const 2
  rw [zero_add, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-d),
    hL.eventually_gt_atTop 0] with y hy hy' hL'
  have hs := saddle_pos hq hy
  have hd : 0 < y + d := by linarith
  simp only [Function.comp_apply, id_eq]
  rw [Real.log_div (by positivity : saddle q y ^ 2 * (y + d) ≠ 0) hL'.ne',
    Real.log_mul (pow_ne_zero _ hs.ne') hd.ne', Real.log_pow]
  rw [one_div, Real.log_inv] at hL' ⊢
  have hl : Real.log (saddle q y) ≠ 0 := by linarith
  push_cast
  field_simp
  ring

theorem isEquivalent_log_saddle_add (hq : 1 < q) (d : ℝ) :
    (fun y => Real.log (1 / saddle q y)) ~[atTop] fun y => Real.log (y + d) / 2 := by
  apply isEquivalent_of_tendsto_one
  have h := (tendsto_log_add_div_log_saddle hq d).inv₀ two_ne_zero |>.mul_const 2
  rw [inv_mul_cancel₀ two_ne_zero] at h
  exact h.congr fun y => by rw [Pi.div_apply, inv_div, div_div_eq_mul_div]; ring

theorem tendsto_four_sq_saddle_add (hq : 1 < q) (d : ℝ) :
    Tendsto (fun y => 4 * saddle q y ^ 2 * (y + d) / Real.log (y + d)) atTop (𝓝 1) := by
  have h := ((tendsto_scaled_saddle_add hq d).div
    (tendsto_log_add_div_log_saddle hq d) two_ne_zero).const_mul 4
  rw [show (4 : ℝ) * (1 / 2 / 2) = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_log_saddle_atTop hq).eventually_gt_atTop 0] with y hL
  rw [Pi.div_apply, div_div_div_cancel_right₀ hL.ne']
  ring

theorem isEquivalent_saddle_add (hq : 1 < q) (d : ℝ) :
    saddle q ~[atTop] fun y => (1 / 2) * Real.sqrt (Real.log (y + d) / (y + d)) := by
  apply isEquivalent_of_tendsto_one
  have h := (tendsto_four_sq_saddle_add hq d).sqrt
  rw [Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hs := saddle_pos hq hy
  have he : 4 * saddle q y ^ 2 * (y + d) / Real.log (y + d) =
      (2 * saddle q y) ^ 2 / (Real.log (y + d) / (y + d)) := by
    rw [div_div_eq_mul_div]
    ring
  rw [Pi.div_apply, he, Real.sqrt_div (sq_nonneg _) _, Real.sqrt_sq (by positivity)]
  ring

theorem isEquivalent_inv_saddle_add (hq : 1 < q) (d : ℝ) :
    (fun y => 1 / saddle q y) ~[atTop] fun y => 2 * Real.sqrt ((y + d) / Real.log (y + d)) := by
  simp only [one_div]
  refine (isEquivalent_saddle_add hq d).inv.congr_right (Eventually.of_forall fun y => ?_)
  rw [Pi.inv_apply, mul_inv, ← Real.sqrt_inv, inv_div, inv_div, div_one]

theorem isEquivalent_inv_sq_saddle_add (hq : 1 < q) (d : ℝ) :
    (fun y => 1 / saddle q y ^ 2) ~[atTop] fun y => 4 * (y + d) / Real.log (y + d) := by
  apply isEquivalent_of_tendsto_one
  have h := (tendsto_four_sq_saddle_add hq d).inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr fun y => ?_
  rw [Pi.div_apply, inv_div, div_div_eq_mul_div, div_mul_eq_div_div]
  field

/-- Equation (10), written in terms of `t = log_q X` and `y = t - (q - 1)`. -/
theorem saddle_scale (hq : 1 < q) :
    let y := fun t : ℝ => t - ((q : ℝ) - 1)
    (y ~[atTop] fun t => Real.log (1 / saddle q (y t)) / (2 * saddle q (y t) ^ 2)) ∧
    ((fun t => Real.log (1 / saddle q (y t))) ~[atTop] fun t => Real.log t / 2) := by
  let d := (q : ℝ) - 1
  have hy : Tendsto (fun t : ℝ => t - d) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ tendsto_id
  refine ⟨(isEquivalent_saddle_cutoff hq).comp_tendsto hy, ?_⟩
  exact ((isEquivalent_log_saddle_add hq d).comp_tendsto hy).congr_right
    (Eventually.of_forall fun t => by rw [Function.comp_apply, sub_add_cancel])

#print axioms abel_prime_log_error
#print axioms abel_prime_log_exp
#print axioms isEquivalent_sum_primesLE
#print axioms tendsto_support_closed_interval_card
#print axioms support_estimates
#print axioms isEquivalent_meanCost
#print axioms saddle_scale
#print axioms isEquivalent_saddle_add
#print axioms isEquivalent_inv_saddle_add
#print axioms isEquivalent_inv_sq_saddle_add

end

end Sidep.PrimeBalance
