module

public import PrimeBalance.Euler
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The centered prime factors in the local limit argument

We work with the Fourier convention `exp (i ξ x)`. The variables have the
discrete laws `localMass` proved in `Euler`. We bound the actual infinite
product of their characteristic functions, including products with exponent
restrictions for the joint limit.
-/

@[expose] public section

namespace Sidep.PrimeBalance

open Filter Set Asymptotics
open scoped Topology

noncomputable section

def charPhase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

@[simp] theorem charPhase_zero : charPhase 0 = 1 := by simp [charPhase]

@[simp] theorem norm_charPhase (x : ℝ) : ‖charPhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

theorem charPhase_add (x y : ℝ) : charPhase (x + y) = charPhase x * charPhase y := by
  rw [charPhase, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem charPhase_nat_mul (x : ℝ) (j : ℕ) :
    charPhase ((j : ℝ) * x) = charPhase x ^ j := by
  rw [charPhase, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]
  rfl

theorem norm_charPhase_sub_one (x : ℝ) : ‖charPhase x - 1‖ ≤ 2 * |x| := by
  by_cases hx : |x| ≤ 1
  · have h : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
    exact (Complex.norm_exp_sub_one_le (h.trans_le hx)).trans_eq (by rw [h])
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_charPhase, norm_one]
    linarith

def centeredCost (q p : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  s * primeExponentCost q p j - s * localMean q p s

def localCharTerm (q p : ℕ) (s ξ : ℝ) (j : ℕ) : ℂ :=
  (localMass q p s j : ℂ) * charPhase (ξ * centeredCost q p s j)

def localChar (q p : ℕ) (s ξ : ℝ) : ℂ := ∑' j, localCharTerm q p s ξ j

def primeChar (q : ℕ) (s ξ : ℝ) (p : ℕ) : ℂ :=
  if q < p ∧ p.Prime then localChar q p s ξ else 1

/-- Characteristic function of the independent centered sum, as an Euler product. -/
def costChar (q : ℕ) (s ξ : ℝ) : ℂ := ∏' p, primeChar q s ξ p

/-- Conditional characteristic function of `λ G`, where `G` starts at one. -/
def geometricChar (l ξ : ℝ) : ℂ :=
  charPhase (ξ * l) * (1 - (Real.exp (-l) : ℂ)) /
    (1 - (Real.exp (-l) : ℂ) * charPhase (ξ * l))

variable {q p : ℕ} {s ξ l : ℝ}

theorem norm_localCharTerm (hq : 1 < q) (hp : q < p) (hs : 0 < s) (ξ : ℝ) (j : ℕ) :
    ‖localCharTerm q p s ξ j‖ = localMass q p s j := by
  rw [localCharTerm, norm_mul, norm_charPhase, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (localMass_pos hq hp hs j).le]

theorem hasSum_localChar (hq : 1 < q) (hp : q < p) (hs : 0 < s) (ξ : ℝ) :
    HasSum (localCharTerm q p s ξ) (localChar q p s ξ) :=
  ((hasSum_localMass hq hp hs).summable.of_norm_bounded
    (fun j => (norm_localCharTerm hq hp hs ξ j).le)).hasSum

theorem norm_localChar_le_one (hq : 1 < q) (hp : q < p) (hs : 0 < s) (ξ : ℝ) :
    ‖localChar q p s ξ‖ ≤ 1 :=
  (hasSum_localChar hq hp hs ξ).norm_le_of_bounded (hasSum_localMass hq hp hs)
    fun j => (norm_localCharTerm hq hp hs ξ j).le

theorem localChar_zero (hq : 1 < q) (hp : q < p) (hs : 0 < s) : localChar q p s 0 = 1 := by
  refine (hasSum_localChar hq hp hs 0).unique ?_
  unfold localCharTerm
  simpa only [zero_mul, charPhase_zero, mul_one, Complex.ofReal_one] using
    Complex.hasSum_ofReal.mpr (hasSum_localMass hq hp hs)

/-! ## Summing the geometric part and restoring the atom at zero -/

theorem hasSum_geometricChar (hq : 1 < q) (hp : q < p) (hs : 0 < s) (ξ : ℝ) :
    HasSum (fun j : ℕ => (activeMass q p s j : ℂ) *
      charPhase (ξ * (s * costStep q p) * ((j : ℝ) + 1)))
      (geometricChar (s * costStep q p) ξ) := by
  let r := Real.exp (-(s * costStep q p))
  let z := charPhase (ξ * (s * costStep q p))
  have hr : r < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hs (costStep_pos hq hp)))
  have hz : ‖(r : ℂ) * z‖ < 1 := by
    rw [norm_mul, norm_charPhase, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hr
  have h := (hasSum_geometric_of_norm_lt_one hz).mul_left (z * (1 - (r : ℂ)))
  rw [geometricChar, div_eq_mul_inv]
  refine h.congr_fun fun j => ?_
  rw [show ξ * (s * costStep q p) * ((j : ℝ) + 1) =
      ξ * (s * costStep q p) + (j : ℝ) * (ξ * (s * costStep q p)) by ring,
    charPhase_add, charPhase_nat_mul, activeMass, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_pow, mul_pow]
  unfold z r
  ring

theorem localChar_eq (hq : 1 < q) (hp : q < p) (hs : 0 < s) (ξ : ℝ) :
    localChar q p s ξ = charPhase (-(ξ * (s * localMean q p s))) *
      ((1 - (activity q p s : ℂ)) + (activity q p s : ℂ) *
        charPhase (ξ * (s * ((p : ℝ) - 1))) * geometricChar (s * costStep q p) ξ) := by
  refine (hasSum_localChar hq hp hs ξ).unique ?_
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  have h0 : localCharTerm q p s ξ 0 =
      charPhase (-(ξ * (s * localMean q p s))) * (1 - (activity q p s : ℂ)) := by
    rw [localCharTerm, localMass_zero hq hp hs, Complex.ofReal_sub, Complex.ofReal_one,
      centeredCost, primeExponentCost_zero, mul_zero, zero_sub, mul_neg, mul_comm]
  rw [h0, mul_add, add_sub_cancel_left, ← mul_assoc]
  refine ((hasSum_geometricChar hq hp hs ξ).mul_left _).congr_fun fun j => ?_
  have he : ξ * centeredCost q p s (j + 1) =
      -(ξ * (s * localMean q p s)) + ξ * (s * ((p : ℝ) - 1)) +
        ξ * (s * costStep q p) * ((j : ℝ) + 1) := by
    rw [centeredCost, primeExponentCost_succ]
    ring
  rw [localCharTerm, localMass_succ hq hp hs, Complex.ofReal_mul, he,
    charPhase_add, charPhase_add]
  ring

private theorem norm_sq_geometric_den (r x : ℝ) :
    ‖1 - (r : ℂ) * charPhase x‖ ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - Real.cos x) := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul,
    Complex.normSq_eq_norm_sq (charPhase x), norm_charPhase, Complex.normSq_ofReal]
  simp only [Complex.normSq_one, one_mul, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, charPhase, Complex.exp_ofReal_mul_I_re]
  ring

theorem norm_sq_geometricChar (hl : 0 < l) (ξ : ℝ) :
    ‖geometricChar l ξ‖ ^ 2 = (1 + 2 * Real.exp (-l) * (1 - Real.cos (ξ * l)) /
      (1 - Real.exp (-l)) ^ 2)⁻¹ := by
  have hr := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have h0 := sub_pos.mpr hr
  rw [geometricChar, norm_div, norm_mul, norm_charPhase, one_mul, div_pow,
    norm_sq_geometric_den, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg h0.le]
  rw [← inv_div, add_div, div_self (pow_ne_zero 2 h0.ne')]

theorem norm_geometricChar (hl : 0 < l) (ξ : ℝ) :
    ‖geometricChar l ξ‖ = (Real.sqrt (1 + 2 * Real.exp (-l) * (1 - Real.cos (ξ * l)) /
      (1 - Real.exp (-l)) ^ 2))⁻¹ := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_geometricChar hl, Real.sqrt_inv]

private theorem cos_loss {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 / 4 ≤ 1 - Real.cos x := by
  have h := (abs_le.mp (Real.cos_bound hx)).2
  have hu : |x| ^ 4 ≤ x ^ 2 := by
    rw [← sq_abs x, show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact pow_le_of_le_one (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hx) (by decide)
  linarith only [h, hu, sq_nonneg x]

private theorem geom_quadratic (hl : 0 < l) (hl' : l ≤ 1 / 2) (hx : |ξ * l| ≤ 1) :
    (1 + ξ ^ 2 / 4) * ‖geometricChar l ξ‖ ^ 2 ≤ 1 := by
  have hr := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have h0 := sub_pos.mpr hr
  have he := Real.add_one_le_exp (-l)
  have hu : 1 - Real.exp (-l) ≤ l := by linarith
  have hc := sub_nonneg.mpr (Real.cos_le_one (ξ * l))
  have h : ξ ^ 2 / 4 ≤ 2 * Real.exp (-l) * (1 - Real.cos (ξ * l)) /
      (1 - Real.exp (-l)) ^ 2 := by
    rw [le_div_iff₀ (pow_pos h0 2)]
    calc
      _ ≤ ξ ^ 2 / 4 * l ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hu 2) (by positivity)
      _ = (ξ * l) ^ 2 / 4 := by ring
      _ ≤ _ := (cos_loss hx).trans (le_mul_of_one_le_left hc (by linarith))
  rw [norm_sq_geometricChar hl, ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (by linarith)

private theorem norm_geometricChar_le (hl : 0 < l) (hl' : l ≤ 1 / 2) (hx : |ξ * l| ≤ 1) :
    ‖geometricChar l ξ‖ ≤ 1 - min (ξ ^ 2) 1 / 10 := by
  have h := geom_quadratic hl hl' hx
  have h1 : ‖geometricChar l ξ‖ ^ 2 ≤ 1 := by
    exact (le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)).trans h
  have h2 : (1 + min (ξ ^ 2) 1 / 4) * ‖geometricChar l ξ‖ ^ 2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans h
    linarith only [min_le_left (ξ ^ 2) 1]
  have h3 := mul_le_mul_of_nonneg_right (min_le_right (ξ ^ 2) 1) (sub_nonneg.mpr h1)
  linarith only [h2, h3, sq_nonneg (1 - ‖geometricChar l ξ‖)]

theorem norm_localChar_damping (hq : 1 < q) (hp : q < p) (hs : 0 < s)
    (ha : 1 / 2 ≤ activity q p s) (hl : s * costStep q p ≤ 1 / 2)
    (hx : |ξ * (s * costStep q p)| ≤ 1) :
    ‖localChar q p s ξ‖ ≤ Real.exp (-(min (ξ ^ 2) 1 / 20)) := by
  have ha0 := (activity_pos hq hp hs).le
  have ha1 := (activity_lt_one hq hp hs).le
  have hm := le_min (sq_nonneg ξ) zero_le_one
  have hg := norm_geometricChar_le (mul_pos hs (costStep_pos hq hp)) hl hx
  rw [localChar_eq hq hp hs, norm_mul, norm_charPhase, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_charPhase, mul_one, Complex.norm_real,
    Real.norm_of_nonneg ha0, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr ha1)]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left hg ha0, mul_le_mul_of_nonneg_right ha hm]

/-! ## Convergence, including restricted exponent events

For a restriction on prime exponents, `A p j` is its weight at exponent `j`.
It may be an indicator. Keeping the zero exponent ensures that discarding
positive exponents changes a factor by at most the activation probability.
-/

def IsCharGate (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ p, A p 0 = 1 ∧ ∀ j, A p j ∈ Icc (0 : ℝ) 1

def gatedLocalChar (q p : ℕ) (s ξ : ℝ) (A : ℕ → ℝ) : ℂ :=
  ∑' j, (A j : ℂ) * localCharTerm q p s ξ j

def gatedPrimeChar (q : ℕ) (s ξ : ℝ) (A : ℕ → ℕ → ℝ) (p : ℕ) : ℂ :=
  if q < p ∧ p.Prime then gatedLocalChar q p s ξ (A p) else 1

def gatedCostChar (q : ℕ) (s ξ : ℝ) (A : ℕ → ℕ → ℝ) : ℂ :=
  ∏' p, gatedPrimeChar q s ξ A p

variable {A : ℕ → ℕ → ℝ}

theorem gatedLocalChar_one (q p : ℕ) (s ξ : ℝ) :
    gatedLocalChar q p s ξ (fun _ => 1) = localChar q p s ξ := by
  simp only [gatedLocalChar, localChar, Complex.ofReal_one, one_mul]

private theorem gated_term_le (hq : 1 < q) (hp : q < p) (hs : 0 < s) (hA : IsCharGate A)
    (ξ : ℝ) (j : ℕ) :
    ‖(A p j : ℂ) * localCharTerm q p s ξ j‖ ≤ localMass q p s j := by
  rw [norm_mul, norm_localCharTerm hq hp hs, Complex.norm_real,
    Real.norm_of_nonneg ((hA p).2 j).1]
  exact mul_le_of_le_one_left (localMass_pos hq hp hs j).le ((hA p).2 j).2

theorem hasSum_gatedLocalChar (hq : 1 < q) (hp : q < p) (hs : 0 < s) (hA : IsCharGate A)
    (ξ : ℝ) : HasSum (fun j => (A p j : ℂ) * localCharTerm q p s ξ j)
      (gatedLocalChar q p s ξ (A p)) :=
  ((hasSum_localMass hq hp hs).summable.of_norm_bounded (gated_term_le hq hp hs hA ξ)).hasSum

theorem norm_gatedPrimeChar_le_one (hq : 1 < q) (hs : 0 < s) (hA : IsCharGate A)
    (ξ : ℝ) (p : ℕ) : ‖gatedPrimeChar q s ξ A p‖ ≤ 1 := by
  unfold gatedPrimeChar
  split
  · next hp =>
    exact (hasSum_gatedLocalChar hq hp.1 hs hA ξ).norm_le_of_bounded (hasSum_localMass hq hp.1 hs)
      (gated_term_le hq hp.1 hs hA ξ)
  · exact norm_one.le

private theorem norm_gatedLocalChar_sub_one (hq : 1 < q) (hp : q < p) (hs : 0 < s)
    (hA : IsCharGate A) (ξ : ℝ) :
    ‖gatedLocalChar q p s ξ (A p) - 1‖ ≤ 2 * |ξ| * s * localMean q p s + 2 * activity q p s := by
  let f := fun j => (A p j : ℂ) * localCharTerm q p s ξ j
  let z := charPhase (-(ξ * (s * localMean q p s)))
  have h := hasSum_gatedLocalChar hq hp hs hA ξ
  have htail : ‖∑' j, f (j + 1)‖ ≤ activity q p s :=
    ((summable_nat_add_iff 1).mpr h.summable).hasSum.norm_le_of_bounded
      (hasSum_localMass_succ hq hp hs) fun j => gated_term_le hq hp hs hA ξ (j + 1)
  have hzero : f 0 = (1 - (activity q p s : ℂ)) * z := by
    simp only [f, (hA p).1, Complex.ofReal_one, one_mul, localCharTerm,
      localMass_zero hq hp hs, Complex.ofReal_sub, centeredCost, primeExponentCost_zero,
      mul_zero, zero_sub, mul_neg, z]
  have he : gatedLocalChar q p s ξ (A p) - 1 =
      (z - 1) - (activity q p s : ℂ) * z + ∑' j, f (j + 1) := by
    change (∑' j, f j) - 1 = _
    rw [(show Summable f from h.summable).tsum_eq_zero_add, hzero]
    ring
  have hz : ‖z - 1‖ ≤ 2 * |ξ| * s * localMean q p s := by
    refine (norm_charPhase_sub_one _).trans_eq ?_
    rw [abs_neg, abs_mul, abs_of_pos (mul_pos hs (localMean_pos hq hp hs))]
    ring
  have hw : ‖(activity q p s : ℂ) * z‖ = activity q p s := by
    rw [norm_mul, norm_charPhase, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (activity_pos hq hp hs).le]
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) htail).trans ?_)
  linarith only [hz, hw]

private theorem norm_prod_contract {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (T : Finset ℕ) :
    ‖∏ i ∈ T, f i‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i)

private theorem prod_sub_one_contract {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (T : Finset ℕ) :
    ‖(∏ i ∈ T, f i) - 1‖ ≤ ∑ i ∈ T, ‖f i - 1‖ := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, show
      f i * (∏ n ∈ T, f n) - 1 = (f i - 1) + f i * ((∏ n ∈ T, f n) - 1) by ring]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf i)).trans ih

private theorem multipliable_contract {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (hd : Summable (fun n => ‖f n - 1‖)) : Multipliable f := by
  rw [multipliable_iff_cauchySeq_finset, Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨S, hS⟩ := Metric.cauchySeq_iff'.mp (summable_iff_cauchySeq_finset.mp hd) ε hε
  refine ⟨S, fun T hT => ?_⟩
  have h := hS T hT
  rw [Real.dist_eq, ← Finset.sum_sdiff hT, add_sub_cancel_right] at h
  rw [dist_eq_norm, ← Finset.prod_sdiff hT, ← sub_one_mul, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_prod_contract hf S)).trans_lt ?_
  exact (prod_sub_one_contract hf _).trans_lt ((le_abs_self _).trans_lt h)

theorem summable_gatedPrimeChar_deviation (hq : 1 < q) (hs : 0 < s) (hA : IsCharGate A) (ξ : ℝ) :
    Summable (fun p => ‖gatedPrimeChar q s ξ A p - 1‖) := by
  have h := ((summable_localMean hq hs).mul_left (2 * |ξ| * s)).add
    ((summable_activity hq hs).mul_left 2)
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  unfold gatedPrimeChar
  split
  · next hp => exact norm_gatedLocalChar_sub_one hq hp.1 hs hA ξ
  · simp

theorem hasProd_gatedCostChar (hq : 1 < q) (hs : 0 < s) (hA : IsCharGate A) (ξ : ℝ) :
    HasProd (gatedPrimeChar q s ξ A) (gatedCostChar q s ξ A) :=
  (multipliable_contract (norm_gatedPrimeChar_le_one hq hs hA ξ)
    (summable_gatedPrimeChar_deviation hq hs hA ξ)).hasProd

private theorem unitGate : IsCharGate (fun _ _ => 1) :=
  fun _ => ⟨rfl, fun _ => ⟨zero_le_one, le_rfl⟩⟩

theorem gatedPrimeChar_one (q : ℕ) (s ξ : ℝ) :
    gatedPrimeChar q s ξ (fun _ _ => 1) = primeChar q s ξ := by
  funext p
  simp only [gatedPrimeChar, primeChar, gatedLocalChar_one]

theorem gatedCostChar_one (q : ℕ) (s ξ : ℝ) :
    gatedCostChar q s ξ (fun _ _ => 1) = costChar q s ξ := by
  rw [gatedCostChar, gatedPrimeChar_one, costChar]

theorem hasProd_costChar (hq : 1 < q) (hs : 0 < s) (ξ : ℝ) :
    HasProd (primeChar q s ξ) (costChar q s ξ) := by
  simpa only [gatedPrimeChar_one, gatedCostChar_one] using hasProd_gatedCostChar hq hs unitGate ξ

theorem norm_gatedCostChar_le_one (hq : 1 < q) (hs : 0 < s) (hA : IsCharGate A) (ξ : ℝ) :
    ‖gatedCostChar q s ξ A‖ ≤ 1 :=
  le_of_tendsto (hasProd_gatedCostChar hq hs hA ξ).norm
    (Eventually.of_forall (norm_prod_contract (norm_gatedPrimeChar_le_one hq hs hA ξ)))

theorem norm_costChar_le_one (hq : 1 < q) (hs : 0 < s) (ξ : ℝ) :
    ‖costChar q s ξ‖ ≤ 1 := by
  simpa only [gatedCostChar_one] using norm_gatedCostChar_le_one hq hs unitGate ξ

theorem costChar_zero (hq : 1 < q) (hs : 0 < s) : costChar q s 0 = 1 := by
  refine (hasProd_costChar hq hs 0).unique (hasProd_one.congr_fun fun p => ?_)
  unfold primeChar
  split
  · next hp => exact localChar_zero hq hp.1 hs
  · rfl

/-! The unnormalized Euler transform has a common centering phase. At the
saddle the mean in the phase is exactly the prescribed cutoff. -/

def localFourierWeight (q p : ℕ) (s ξ : ℝ) (a : ℕ → ℝ) : ℂ :=
  ∑' j, (a j : ℂ) * (Real.exp (-(s * primeExponentCost q p j)) : ℂ) *
    charPhase (ξ * (s * primeExponentCost q p j))

theorem hasSum_localFourierWeight (hq : 1 < q) (hp : q < p) (hs : 0 < s) (hA : IsCharGate A)
    (ξ : ℝ) :
    HasSum (fun j => (A p j : ℂ) * (Real.exp (-(s * primeExponentCost q p j)) : ℂ) *
      charPhase (ξ * (s * primeExponentCost q p j)))
      ((↑(1 + weight q p s) : ℂ) * charPhase (ξ * (s * localMean q p s)) *
        gatedLocalChar q p s ξ (A p)) := by
  refine ((hasSum_gatedLocalChar hq hp hs hA ξ).mul_left _).congr_fun fun j => ?_
  have hmass : (↑(1 + weight q p s) : ℂ) * (localMass q p s j : ℂ) =
      (Real.exp (-(s * primeExponentCost q p j)) : ℂ) := by
    rw [← Complex.ofReal_mul, localMass, mul_div_cancel₀ _
      (add_pos one_pos (weight_pos hq hp hs)).ne']
  have he : ξ * (s * primeExponentCost q p j) =
      ξ * (s * localMean q p s) + ξ * centeredCost q p s j := by
    unfold centeredCost
    ring
  rw [he, charPhase_add, ← hmass, localCharTerm]
  ring

theorem hasProd_fourierWeight (hq : 1 < q) (hs : 0 < s) (hA : IsCharGate A) (ξ : ℝ) :
    HasProd (fun p : ℕ => if q < p ∧ p.Prime then localFourierWeight q p s ξ (A p) else 1)
      ((Real.exp (logProduct q s) : ℂ) * charPhase (ξ * (s * meanCost q s)) *
        gatedCostChar q s ξ A) := by
  let W := fun p : ℕ => if q < p ∧ p.Prime then 1 + weight q p s else 1
  let M := fun p : ℕ => if q < p ∧ p.Prime then localMean q p s else 0
  have hw : HasProd (fun p => (W p : ℂ)) (Real.exp (logProduct q s) : ℂ) := by
    have h : Tendsto (fun T : Finset ℕ => ∏ p ∈ T, W p) atTop (𝓝 (Real.exp (logProduct q s))) :=
      hasProd_weight hq hs
    simpa only [Complex.ofReal_prod] using! h.ofReal
  have hm : HasSum M (meanCost q s) := (summable_localMean hq hs).hasSum
  have hphase : HasProd (fun p => charPhase (ξ * (s * M p)))
      (charPhase (ξ * (s * meanCost q s))) :=
    ((Complex.hasSum_ofReal.mpr ((hm.mul_left s).mul_left ξ)).mul_right Complex.I).cexp
  refine ((hw.mul hphase).mul (hasProd_gatedCostChar hq hs hA ξ)).congr_fun fun p => ?_
  simp only [W, M, gatedPrimeChar]
  split
  · next hp => exact (hasSum_localFourierWeight hq hp.1 hs hA ξ).tsum_eq
  · simp

theorem hasProd_fourierWeight_saddle (hq : 1 < q) {y : ℝ} (hy : 0 < y) (ξ : ℝ) :
    HasProd (fun p : ℕ => if q < p ∧ p.Prime then
      localFourierWeight q p (saddle q y) ξ (fun _ => 1) else 1)
      ((Real.exp (logProduct q (saddle q y)) : ℂ) * charPhase (ξ * (saddle q y * y)) *
        costChar q (saddle q y) ξ) := by
  simpa only [meanCost_saddle hq hy, gatedCostChar_one] using
    hasProd_fourierWeight hq (saddle_pos hq hy) unitGate ξ

/-! ## A block which survives restrictions on finitely many primes

We can use all primes above any fixed `H ≥ q` and below `z/2`. On this
block the entry probabilities are bounded below by `Euler` and the angles
stay small up to frequency `s^(-1/2)`. Chebyshev's bound suffices to count
the primes since we only omit a fixed initial segment.
-/

def dampingTop (s : ℝ) : ℝ := 1 / 2 * Real.log (1 / s) / s

def dampingBlock (H : ℕ) (s : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊dampingTop s⌋₊ \ Nat.primesLE H

theorem mem_dampingBlock {H : ℕ} (h : p ∈ dampingBlock H s) :
    H < p ∧ p.Prime ∧ (p : ℝ) ≤ dampingTop s := by
  obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hin
  exact ⟨lt_of_not_ge fun h => hout (Nat.mem_primesLE.mpr ⟨h, hprime⟩), hprime,
    (Nat.le_floor_iff' hprime.ne_zero).mp hle⟩

private theorem tendsto_logReciprocal :
    Tendsto (fun s : ℝ => Real.log (1 / s)) (𝓝[>] 0) atTop := by
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

theorem tendsto_dampingTop : Tendsto dampingTop (𝓝[>] 0) atTop := by
  have h := (tendsto_logReciprocal.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
    |>.atTop_mul_atTop₀ tendsto_inv_nhdsGT_zero
  unfold dampingTop
  simpa only [div_eq_mul_inv] using h

private theorem log_below_dampingTop (hs : 0 < s) (hL : 1 ≤ Real.log (1 / s))
    {x : ℝ} (hx : 0 < x) (h : x ≤ dampingTop s) :
    Real.log x ≤ 2 * Real.log (1 / s) := by
  have hL' := zero_lt_one.trans_le hL
  have hu : x ≤ Real.log (1 / s) * (1 / s) := by
    rw [← mul_div_assoc, mul_one]
    exact h.trans (div_le_div_of_nonneg_right (by linarith) hs.le)
  refine (Real.log_le_log hx hu).trans ?_
  rw [Real.log_mul hL'.ne' (by positivity)]
  linarith only [Real.log_le_self hL'.le]

private theorem dampingTop_primeCounting (hs : 0 < s) (hL : 1 ≤ Real.log (1 / s))
    (h4 : 4 ≤ dampingTop s) :
    Real.log 2 / (8 * s) ≤ (⌊dampingTop s⌋₊.primeCounting : ℝ) := by
  let N := ⌊dampingTop s⌋₊
  have hn : 4 ≤ N := Nat.le_floor (by norm_num; exact h4)
  have hn' : 4 ≤ (N : ℝ) := by exact_mod_cast hn
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL' := zero_lt_one.trans_le hL
  have hb : (N : ℝ) ≤ dampingTop s := Nat.floor_le (by linarith)
  have h : Real.log (1 / s) / (4 * s) ≤ (N : ℝ) := by
    have hm : 1 / 2 * Real.log (1 / s) / s ≤ (N : ℝ) + 1 :=
      (Nat.lt_floor_add_one (dampingTop s)).le
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hs).mp hm, hs, mul_le_mul_of_nonneg_right hn' hs.le]
  calc
    _ = Real.log (1 / s) / (4 * s) * Real.log 2 / (2 * Real.log (1 / s)) := by
      field_simp
      norm_num
    _ ≤ (N : ℝ) * Real.log 2 / Real.log N :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h h2.le) hl
        (log_below_dampingTop hs hL (by linarith) hb)
    _ ≤ _ := Chebyshev.pi_ge_of_four_le hn

theorem eventually_dampingBlock_card (H : ℕ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.log 2 / (16 * s) ≤ ((dampingBlock H s).card : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsmall := tendsto_inv_nhdsGT_zero.const_mul_atTop (show 0 < Real.log 2 / 16 by positivity)
  filter_upwards [self_mem_nhdsWithin, tendsto_logReciprocal.eventually_ge_atTop 1,
    tendsto_dampingTop.eventually_ge_atTop 4, tendsto_dampingTop.eventually_ge_atTop (H : ℝ),
    hsmall.eventually_ge_atTop (H.primeCounting : ℝ)] with s hs hL h4 hH hπ
  have h := dampingTop_primeCounting hs hL h4
  have hsub := Nat.primesLE_mono (Nat.le_floor hH)
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcard
  have hcard' : ((dampingBlock H s).card : ℝ) + H.primeCounting =
      ⌊dampingTop s⌋₊.primeCounting := by
    unfold dampingBlock
    exact_mod_cast hcard
  have hH' : (H.primeCounting : ℝ) ≤ Real.log 2 / (16 * s) := hπ.trans_eq (by ring)
  have hπ' : 2 * (Real.log 2 / (16 * s)) ≤ (⌊dampingTop s⌋₊.primeCounting : ℝ) := by
    rw [show 2 * (Real.log 2 / (16 * s)) = Real.log 2 / (8 * s) by ring]
    exact h
  linarith only [hcard', hH', hπ']

private theorem tendsto_angle_bound (q : ℕ) :
    Tendsto (fun s : ℝ => s ^ (-(1 / 2) : ℝ) *
      (s * (2 * Real.log (1 / s) / Real.log q))) (𝓝[>] 0) (𝓝 0) := by
  have h := ((tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (-2)).div_const (Real.log q)
  rw [mul_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← mul_assoc (s ^ (-(1 / 2) : ℝ)), ← Real.rpow_add_one (ne_of_gt hs),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, one_div s, Real.log_inv]
  ring

theorem eventually_damping_angles (hq : 1 < q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p : ℕ, q < p → (p : ℝ) ≤ dampingTop s →
      s * costStep q p ≤ 1 / 2 ∧ ∀ ξ : ℝ, |ξ| ≤ s ^ (-(1 / 2) : ℝ) →
        |ξ * (s * costStep q p)| ≤ 1 := by
  have hs1 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const zero_lt_one
  filter_upwards [self_mem_nhdsWithin, hs1, tendsto_logReciprocal.eventually_ge_atTop 1,
    (tendsto_angle_bound q).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with s hs h1 hL hbound p hp htop
  have hs' : 0 < s := hs
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have ha : costStep q p ≤ 2 * Real.log (1 / s) / Real.log q :=
    div_le_div_of_nonneg_right (log_below_dampingTop hs hL (by positivity)
      ((div_le_self (by positivity) hq'.le).trans htop)) (Real.log_pos hq').le
  have hu := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hs'.le)
    (Real.rpow_nonneg hs'.le (-(1 / 2) : ℝ))).trans hbound
  have hstep := mul_pos hs' (costStep_pos hq hp)
  exact ⟨(le_mul_of_one_le_left hstep.le
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs' h1 (by norm_num))).trans hu,
    fun ξ hξ => by
      rw [abs_mul, abs_of_pos hstep]
      exact (mul_le_mul_of_nonneg_right hξ hstep.le).trans (hu.trans (by norm_num))⟩

def dampingRate : ℝ := Real.log 2 / 320

theorem dampingRate_pos : 0 < dampingRate := div_pos (Real.log_pos one_lt_two) (by norm_num)

theorem eventually_gatedCostChar_damping (hq : 1 < q) {H : ℕ} (hH : q ≤ H) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ξ : ℝ, |ξ| ≤ s ^ (-(1 / 2) : ℝ) →
      ∀ A, IsCharGate A → (∀ p ∈ dampingBlock H s, A p = fun _ => 1) →
        ‖gatedCostChar q s ξ A‖ ≤ Real.exp (-(dampingRate * min (ξ ^ 2) 1 / s)) := by
  filter_upwards [self_mem_nhdsWithin, eventually_active_interval hq,
    eventually_damping_angles hq, eventually_dampingBlock_card H]
    with s hs ha hang hcard ξ hξ A hA hfree
  have hblock (p : ℕ) (hp : p ∈ dampingBlock H s) :
      ‖gatedPrimeChar q s ξ A p‖ ≤ Real.exp (-(min (ξ ^ 2) 1 / 20)) := by
    obtain ⟨hlt, hprime, htop⟩ := mem_dampingBlock hp
    have hqp := hH.trans_lt hlt
    have hu := hang p hqp htop
    rw [gatedPrimeChar, ite_eq_left (And.intro hqp hprime), hfree p hp, gatedLocalChar_one]
    exact norm_localChar_damping hq hqp hs (ha p hqp htop).1 hu.1 (hu.2 ξ hξ)
  refine le_of_tendsto (hasProd_gatedCostChar hq hs hA ξ).norm ?_
  filter_upwards [eventually_ge_atTop (dampingBlock H s)] with T hT
  rw [← Finset.prod_sdiff hT, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (norm_prod_contract (norm_gatedPrimeChar_le_one hq hs hA ξ) _)).trans ?_
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hblock).trans ?_
  rw [Finset.prod_const, ← Real.exp_nat_mul]
  apply Real.exp_monotone
  have hm := le_min (sq_nonneg ξ) zero_le_one
  refine (mul_le_mul_of_nonpos_right hcard
    (neg_nonpos.mpr (div_nonneg hm (by norm_num)))).trans_eq ?_
  unfold dampingRate
  ring

theorem eventually_costChar_damping (hq : 1 < q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ξ : ℝ, |ξ| ≤ s ^ (-(1 / 2) : ℝ) →
      ‖costChar q s ξ‖ ≤ Real.exp (-(dampingRate * min (ξ ^ 2) 1 / s)) := by
  filter_upwards [eventually_gatedCostChar_damping hq le_rfl] with s h ξ hξ
  rw [← gatedCostChar_one]
  exact h ξ hξ _ unitGate fun _ _ => rfl

/-! ## The restriction in Section 7 -/

def extremeCutoff (q : ℕ) (s x : ℝ) : ℝ :=
  (2 * Real.log (1 / s) - 2 * Real.log (Real.log (1 / s)) + Real.log (Real.log q) + x) / s

def jointGate (q : ℕ) (s x : ℝ) (J : Finset ℕ) (u : ℕ → ℝ) (p j : ℕ) : ℝ :=
  if (p ∈ J → s * costStep q p * j ≤ u p) ∧ (extremeCutoff q s x < p → j = 0) then 1 else 0

theorem isCharGate_jointGate (q : ℕ) (s x : ℝ) (J : Finset ℕ) {u : ℕ → ℝ}
    (hu : ∀ p ∈ J, 0 ≤ u p) : IsCharGate (jointGate q s x J u) := by
  intro p
  constructor
  · simp only [jointGate, Nat.cast_zero, mul_zero]
    exact ite_eq_left ⟨hu p, fun _ => trivial⟩
  · intro j
    unfold jointGate
    split <;> simp

theorem eventually_dampingTop_le_extremeCutoff (q : ℕ) (x : ℝ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), dampingTop s ≤ extremeCutoff q s x := by
  filter_upwards [self_mem_nhdsWithin, tendsto_logReciprocal.eventually_ge_atTop 1,
    tendsto_logReciprocal.eventually_ge_atTop (4 * Real.log 2 - 2 * Real.log (Real.log q) - 2 * x)]
    with s hs hL h
  have hL' : 0 < Real.log (1 / s) := zero_lt_one.trans_le hL
  have hl := Real.log_le_self (show 0 ≤ Real.log (1 / s) / 2 by positivity)
  rw [Real.log_div hL'.ne' two_ne_zero] at hl
  exact div_le_div_of_nonneg_right (by linarith only [h, hl]) (le_of_lt hs)

theorem eventually_jointGate_damping (hq : 1 < q) (x : ℝ) (J : Finset ℕ) {u : ℕ → ℝ}
    (hu : ∀ p ∈ J, 0 ≤ u p) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ξ : ℝ, |ξ| ≤ s ^ (-(1 / 2) : ℝ) →
      ‖gatedCostChar q s ξ (jointGate q s x J u)‖ ≤
        Real.exp (-(dampingRate * min (ξ ^ 2) 1 / s)) := by
  filter_upwards [eventually_gatedCostChar_damping hq (le_max_left q (J.sup id)),
    eventually_dampingTop_le_extremeCutoff q x] with s hd hx ξ hξ
  refine hd ξ hξ _ (isCharGate_jointGate q s x J hu) fun p hp => ?_
  obtain ⟨hp', _, htop⟩ := mem_dampingBlock hp
  have hj : p ∉ J := fun h => (not_le_of_gt hp') <|
    (show p ≤ J.sup id from Finset.le_sup (f := id) h).trans (le_max_right _ _)
  have hw : ¬extremeCutoff q s x < (p : ℝ) := not_lt.mpr (htop.trans hx)
  funext j
  simp [jointGate, hj, hw]

/-! ## Frequencies between the central and outer windows -/

def middleError (s : ℝ) : ℝ := Real.exp (-(dampingRate * s ^ (-(1 / 5) : ℝ)))

private theorem damping_le_middleError (hs : 0 < s) (hs1 : s ≤ 1)
    (hx : s ^ (2 / 5 : ℝ) ≤ |ξ|) :
    Real.exp (-(dampingRate * min (ξ ^ 2) 1 / s)) ≤ middleError s := by
  have hw := Real.rpow_nonneg hs.le (2 / 5 : ℝ)
  have hu := Real.rpow_le_one hs.le hs1 (by norm_num : (0 : ℝ) ≤ 2 / 5)
  have hm : (s ^ (2 / 5 : ℝ)) ^ 2 ≤ min (ξ ^ 2) 1 := by
    apply le_min
    · simpa only [sq_abs] using pow_le_pow_left₀ hw hx 2
    · exact pow_le_one₀ hw hu
  apply Real.exp_monotone
  rw [neg_le_neg_iff, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ dampingRate_pos.le
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hm hs.le)
  rw [← Real.rpow_mul_natCast hs.le, ← Real.rpow_sub_one hs.ne']
  norm_num

theorem eventually_costChar_middle (hq : 1 < q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ξ : ℝ, s ^ (2 / 5 : ℝ) ≤ |ξ| →
      |ξ| ≤ s ^ (-(1 / 2) : ℝ) → ‖costChar q s ξ‖ ≤ middleError s := by
  have hs1 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const zero_lt_one
  filter_upwards [self_mem_nhdsWithin, hs1, eventually_costChar_damping hq]
    with s hs h1 hd ξ hx hy
  exact (hd ξ hy).trans (damping_le_middleError hs h1 hx)

theorem middleError_isLittleO (hq : 1 < q) :
    middleError =o[𝓝[>] 0] fun s => 1 / Real.sqrt (s ^ 2 * deriv (deriv (logProduct q)) s) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp
    ((tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 5 : ℝ) < 0)).const_mul_atTop
      dampingRate_pos)).div_const (dampingRate ^ 5)
  rw [zero_div] at h
  refine IsLittleO.trans ?_ (isLittleO_identity_inv_sqrt_scaledVariance hq)
  refine (isLittleO_iff_tendsto' ?_).mpr (h.congr' ?_)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact fun hz => (ne_of_gt hs hz).elim
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hc := dampingRate_pos
    have hs' : 0 < s := hs
    simp only [Function.comp_apply, middleError, mul_pow]
    rw [← Real.rpow_mul_natCast hs'.le, show -(1 / 5 : ℝ) * ↑(5 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
    field_simp

/-! ## Central comparison, one factor

We compare the characteristic factor directly with the exponential of its
quadratic term. This avoids choosing complex logarithms. For `X = ξ Z` let
`a = E X² / 2` and `b = E |X|³`. From `t X² ≤ t³ + |X|³`, applied at `1`
and then at `a`, one gets `a ≤ 1` and `a² ≤ b` whenever `b ≤ 1`.
-/

private def phasePolynomial (x : ℝ) : ℂ :=
  1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2

private theorem phase_taylor (x : ℝ) :
    ‖charPhase x - phasePolynomial x‖ ≤ 4 * |x| ^ 3 := by
  have hx : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  rcases le_total |x| 1 with h | h
  · have hsum : ∑ n ∈ Finset.range 3, ((x : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) =
        phasePolynomial x := by
      norm_num [Finset.sum_range_succ, Nat.factorial, phasePolynomial, mul_pow, Complex.I_sq]
      ring
    have ht := Complex.exp_bound (hx.trans_le h) (by decide : 0 < 3)
    rw [hsum, hx] at ht
    refine ht.trans ?_
    norm_num [Nat.factorial]
    linarith only [show 0 ≤ |x| ^ 3 by positivity]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_charPhase, phasePolynomial]
    have h1 := norm_add_le (1 : ℂ) ((x : ℂ) * Complex.I)
    have h2 := norm_sub_le (1 + (x : ℂ) * Complex.I) ((x : ℂ) ^ 2 / 2)
    rw [norm_one, hx] at h1
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      show ‖(2 : ℂ)‖ = 2 by norm_num] at h2
    have hu := pow_le_pow_right₀ h (by decide : 2 ≤ 3)
    have hl := le_self_pow₀ h (by decide : (3 : ℕ) ≠ 0)
    linarith only [h1, h2, hu, hl, h]

private def localQuadratic (q p : ℕ) (s ξ : ℝ) : ℝ :=
  ξ ^ 2 / 2 * (s ^ 2 * localVariance q p s)

private def localCubic (q p : ℕ) (s ξ : ℝ) : ℝ :=
  |ξ| ^ 3 * ∑' j, localThirdTerm q p s j

private theorem localQuadratic_nonneg (hq : 1 < q) (hp : q < p) (hs : 0 < s) (ξ : ℝ) :
    0 ≤ localQuadratic q p s ξ := by
  have := localVariance_pos hq hp hs
  unfold localQuadratic
  positivity

private theorem localCubic_nonneg (hq : 1 < q) (hp : q < p) (hs : 0 < s) (ξ : ℝ) :
    0 ≤ localCubic q p s ξ :=
  mul_nonneg (by positivity) (tsum_nonneg (localThirdTerm_nonneg hq hp hs))

private theorem centered_first (hq : 1 < q) (hp : q < p) (hs : 0 < s) (ξ : ℝ) :
    HasSum (fun j => ξ * centeredCost q p s j * localMass q p s j) 0 := by
  have h := (((hasSum_localMean hq hp hs).mul_left s).sub
    ((hasSum_localMass hq hp hs).mul_left (s * localMean q p s))).mul_left ξ
  rw [mul_one, sub_self, mul_zero] at h
  refine h.congr_fun fun j => ?_
  unfold centeredCost
  ring

private theorem centered_second (hq : 1 < q) (hp : q < p) (hs : 0 < s) (ξ : ℝ) :
    HasSum (fun j => (ξ * centeredCost q p s j) ^ 2 * localMass q p s j)
      (2 * localQuadratic q p s ξ) := by
  rw [localQuadratic, show 2 * (ξ ^ 2 / 2 * (s ^ 2 * localVariance q p s)) =
    (ξ * s) ^ 2 * localVariance q p s by ring]
  refine ((hasSum_localVariance hq hp hs).mul_left ((ξ * s) ^ 2)).congr_fun fun j => ?_
  unfold centeredCost
  ring

private theorem centered_third (hq : 1 < q) (hp : q < p) (hs : 0 < s) (ξ : ℝ) :
    HasSum (fun j => |ξ * centeredCost q p s j| ^ 3 * localMass q p s j)
      (localCubic q p s ξ) := by
  refine (((localThird_bound hq hp hs).1.hasSum).mul_left (|ξ| ^ 3)).congr_fun fun j => ?_
  rw [abs_mul, mul_pow, mul_assoc]
  rfl

private theorem polynomial_sum (hq : 1 < q) (hp : q < p) (hs : 0 < s) (ξ : ℝ) :
    HasSum (fun j => (localMass q p s j : ℂ) * phasePolynomial (ξ * centeredCost q p s j))
      (1 - (localQuadratic q p s ξ : ℂ)) := by
  have h0 := Complex.hasSum_ofReal.mpr (hasSum_localMass hq hp hs)
  have h1 := (Complex.hasSum_ofReal.mpr (centered_first hq hp hs ξ)).mul_right Complex.I
  have h2 := (Complex.hasSum_ofReal.mpr (centered_second hq hp hs ξ)).div_const (2 : ℂ)
  have h := (h0.add h1).sub h2
  rw [show (↑(1 : ℝ) : ℂ) + ↑(0 : ℝ) * Complex.I - ↑(2 * localQuadratic q p s ξ) / 2 =
      1 - (localQuadratic q p s ξ : ℂ) by push_cast; ring] at h
  refine h.congr_fun fun j => ?_
  unfold phasePolynomial
  push_cast
  ring

theorem localChar_taylor (hq : 1 < q) (hp : q < p) (hs : 0 < s) (ξ : ℝ) :
    ‖localChar q p s ξ - (1 - ((ξ ^ 2 / 2 * (s ^ 2 * localVariance q p s) : ℝ) : ℂ))‖ ≤
      4 * (|ξ| ^ 3 * ∑' j, localThirdTerm q p s j) := by
  have h := (hasSum_localChar hq hp hs ξ).sub (polynomial_sum hq hp hs ξ)
  refine h.norm_le_of_bounded ((centered_third hq hp hs ξ).mul_left 4) fun j => ?_
  rw [localCharTerm, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (localMass_pos hq hp hs j).le]
  refine (mul_le_mul_of_nonneg_left (phase_taylor _) (localMass_pos hq hp hs j).le).trans_eq ?_
  ring

private theorem bound_scalar_sq {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    t * x ^ 2 ≤ t ^ 3 + |x| ^ 3 := by
  rw [← sq_abs x]
  rcases le_total |x| t with h | h
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) h 2) ht).trans ?_
    rw [← pow_succ']
    exact le_add_of_nonneg_right (by positivity)
  · refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ?_
    rw [← pow_succ']
    exact le_add_of_nonneg_left (by positivity)

private theorem localQuadratic_small (hq : 1 < q) (hp : q < p) (hs : 0 < s)
    (hb : localCubic q p s ξ ≤ 1) :
    localQuadratic q p s ξ ≤ 1 ∧ localQuadratic q p s ξ ^ 2 ≤ localCubic q p s ξ := by
  have aux (t : ℝ) (ht : 0 ≤ t) :
      t * (2 * localQuadratic q p s ξ) ≤ t ^ 3 + localCubic q p s ξ := by
    have h := ((hasSum_localMass hq hp hs).mul_left (t ^ 3)).add (centered_third hq hp hs ξ)
    rw [mul_one] at h
    refine hasSum_le (fun j => ?_) ((centered_second hq hp hs ξ).mul_left t) h
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (bound_scalar_sq ht _) (localMass_pos hq hp hs j).le
  have ha : localQuadratic q p s ξ ≤ 1 := by linarith only [aux 1 zero_le_one, hb]
  refine ⟨ha, ?_⟩
  linarith only [aux _ (localQuadratic_nonneg hq hp hs ξ),
    mul_le_mul_of_nonneg_right ha (sq_nonneg (localQuadratic q p s ξ))]

private theorem exp_remainder {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ‖(1 - (a : ℂ)) - ↑(Real.exp (-a))‖ ≤ a ^ 2 := by
  have h : ‖-a‖ ≤ 1 := by rwa [norm_neg, Real.norm_of_nonneg ha]
  have he := Real.norm_exp_sub_one_sub_id_le h
  rw [norm_neg, Real.norm_of_nonneg ha] at he
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    Complex.norm_real, norm_sub_rev, show Real.exp (-a) - (1 - a) = Real.exp (-a) - 1 - -a by ring]
  exact he

private theorem local_relative_bound (hq : 1 < q) (hp : q < p) (hs : 0 < s)
    (hb : localCubic q p s ξ ≤ 1) :
    ‖localChar q p s ξ * (Real.exp (localQuadratic q p s ξ) : ℂ) - 1‖ ≤
      (5 * Real.exp 1) * localCubic q p s ξ := by
  let a := localQuadratic q p s ξ
  let b := localCubic q p s ξ
  obtain ⟨ha, ha2⟩ := localQuadratic_small hq hp hs hb
  have h0 := localQuadratic_nonneg hq hp hs ξ
  have h₁ : ‖localChar q p s ξ - (1 - (a : ℂ))‖ ≤ 4 * b := localChar_taylor hq hp hs ξ
  have h₂ : ‖(1 - (a : ℂ)) - ↑(Real.exp (-a))‖ ≤ b := (exp_remainder h0 ha).trans ha2
  have he : ‖localChar q p s ξ - ↑(Real.exp (-a))‖ ≤ 5 * b := by
    rw [← sub_add_sub_cancel _ (1 - (a : ℂ)) _]
    refine (norm_add_le _ _).trans ?_
    linarith only [h₁, h₂]
  have hi : (Real.exp (-a) : ℂ) * (Real.exp a : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  change ‖localChar q p s ξ * (Real.exp a : ℂ) - 1‖ ≤ 5 * Real.exp 1 * b
  rw [← hi, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hb0 : 0 ≤ b := localCubic_nonneg hq hp hs ξ
  refine (mul_le_mul he (Real.exp_monotone ha) (Real.exp_pos _).le (by positivity)).trans_eq ?_
  ring

/-! ## Central comparison for the infinite product

If `‖f p - g p‖ ≤ b p` and `‖g p‖ ≤ 1`, the finite product error is at
most `exp (∑ b p) - 1`. Applied *after* multiplying back the Gaussian, this
controls the relative error even when the Gaussian itself is very small.
-/

private theorem prod_comparison {f g : ℕ → ℂ} {b : ℕ → ℝ} (hg : ∀ p, ‖g p‖ ≤ 1)
    (h : ∀ p, ‖f p - g p‖ ≤ b p) (T : Finset ℕ) :
    ‖(∏ p ∈ T, f p) - ∏ p ∈ T, g p‖ ≤ Real.exp (∑ p ∈ T, b p) - 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hf : ‖f i‖ ≤ Real.exp (b i) := by
      calc
        _ = ‖(f i - g i) + g i‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans ((add_le_add (h i) (hg i)).trans (Real.add_one_le_exp _))
    have he : ‖f i - g i‖ ≤ Real.exp (b i) - 1 :=
      (h i).trans (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, Real.exp_add,
      show f i * (∏ p ∈ T, f p) - g i * (∏ p ∈ T, g p) =
        f i * ((∏ p ∈ T, f p) - ∏ p ∈ T, g p) + (f i - g i) * (∏ p ∈ T, g p) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h₁ := mul_le_mul hf ih (norm_nonneg _) (Real.exp_pos _).le
    have h₂ := (mul_le_of_le_one_right (norm_nonneg _) (norm_prod_contract hg T)).trans he
    linarith only [h₁, h₂]

private theorem hasProd_comparison {f g : ℕ → ℂ} {b : ℕ → ℝ} {x y : ℂ} {B : ℝ}
    (hf : HasProd f x) (hg : HasProd g y) (hb : HasSum b B)
    (hg1 : ∀ p, ‖g p‖ ≤ 1) (h : ∀ p, ‖f p - g p‖ ≤ b p) :
    ‖x - y‖ ≤ Real.exp B - 1 := by
  have hf' : Tendsto (fun T : Finset ℕ => ∏ p ∈ T, f p) atTop (𝓝 x) := hf
  have hg' : Tendsto (fun T : Finset ℕ => ∏ p ∈ T, g p) atTop (𝓝 y) := hg
  have hb' : Tendsto (fun T : Finset ℕ => ∑ p ∈ T, b p) atTop (𝓝 B) := hb
  exact le_of_tendsto_of_tendsto (hf'.sub hg').norm (hb'.rexp.sub_const 1)
    (Eventually.of_forall (prod_comparison hg1 h))

/-- The `V` of the local limit lemma. -/
def charVariance (q : ℕ) (s : ℝ) : ℝ := s ^ 2 * deriv (deriv (logProduct q)) s

theorem charVariance_pos (hq : 1 < q) (hs : 0 < s) : 0 < charVariance q s :=
  mul_pos (pow_pos hs _) (deriv_deriv_logProduct_pos hq hs)

private def primeQuadratic (q : ℕ) (s ξ : ℝ) (p : ℕ) : ℝ :=
  if q < p ∧ p.Prime then localQuadratic q p s ξ else 0

private def primeCubic (q : ℕ) (s ξ : ℝ) (p : ℕ) : ℝ :=
  if q < p ∧ p.Prime then localCubic q p s ξ else 0

private theorem hasSum_primeQuadratic (hq : 1 < q) (hs : 0 < s) (ξ : ℝ) :
    HasSum (primeQuadratic q s ξ) (ξ ^ 2 / 2 * charVariance q s) := by
  rw [charVariance, deriv_deriv_logProduct hq hs]
  refine ((((summable_localVariance hq hs).hasSum).mul_left (s ^ 2)).mul_left
    (ξ ^ 2 / 2)).congr_fun fun p => ?_
  simp only [primeQuadratic, localQuadratic, mul_ite, mul_zero]

private theorem hasProd_quadratic (hq : 1 < q) (hs : 0 < s) (ξ : ℝ) :
    HasProd (fun p => (Real.exp (primeQuadratic q s ξ p) : ℂ))
      (Real.exp (ξ ^ 2 / 2 * charVariance q s) : ℂ) := by
  simpa only [Complex.ofReal_exp] using!
    (Complex.hasSum_ofReal.mpr (hasSum_primeQuadratic hq hs ξ)).cexp

private theorem hasSum_primeCubic (hq : 1 < q) (hs : 0 < s) (ξ : ℝ) :
    HasSum (primeCubic q s ξ) (|ξ| ^ 3 * scaledThirdMoment q s) := by
  refine ((summable_scaledThirdMoment hq hs).hasSum.mul_left (|ξ| ^ 3)).congr_fun fun p => ?_
  simp only [primeCubic, localCubic, mul_ite, mul_zero]

private theorem localCubic_le_sum (hq : 1 < q) (hs : 0 < s) (hp : q < p ∧ p.Prime) (ξ : ℝ) :
    localCubic q p s ξ ≤ |ξ| ^ 3 * scaledThirdMoment q s := by
  have h := hasSum_primeCubic hq hs ξ
  rw [← h.tsum_eq, ← show primeCubic q s ξ p = localCubic q p s ξ by
    rw [primeCubic, ite_eq_left hp]]
  refine h.summable.le_tsum p fun i _ => ?_
  unfold primeCubic
  split
  · next hi => exact localCubic_nonneg hq hi.1 hs ξ
  · exact le_rfl

private theorem prime_relative_bound (hq : 1 < q) (hs : 0 < s)
    (hb : |ξ| ^ 3 * scaledThirdMoment q s ≤ 1) (p : ℕ) :
    ‖primeChar q s ξ p * (Real.exp (primeQuadratic q s ξ p) : ℂ) - 1‖ ≤
      (5 * Real.exp 1) * primeCubic q s ξ p := by
  unfold primeChar primeQuadratic primeCubic
  split
  · next hp =>
    exact local_relative_bound hq hp.1 hs ((localCubic_le_sum hq hs hp ξ).trans hb)
  · simp

theorem costChar_gaussian_comparison (hq : 1 < q) (hs : 0 < s)
    (hb : |ξ| ^ 3 * scaledThirdMoment q s ≤ 1) :
    ‖costChar q s ξ * (Real.exp (ξ ^ 2 / 2 * charVariance q s) : ℂ) - 1‖ ≤
      Real.exp (5 * Real.exp 1 * (|ξ| ^ 3 * scaledThirdMoment q s)) - 1 :=
  hasProd_comparison ((hasProd_costChar hq hs ξ).mul (hasProd_quadratic hq hs ξ))
    (show HasProd (fun _ : ℕ => (1 : ℂ)) 1 from hasProd_one)
    ((hasSum_primeCubic hq hs ξ).mul_left (5 * Real.exp 1))
    (fun _ => norm_one.le) (prime_relative_bound hq hs hb)

def centralError (q : ℕ) (s : ℝ) : ℝ :=
  Real.exp (5 * Real.exp 1 * ((s ^ (2 / 5 : ℝ)) ^ 3 * scaledThirdMoment q s)) - 1

theorem tendsto_centralError (hq : 1 < q) : Tendsto (centralError q) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_window_thirdMoment hq).const_mul (5 * Real.exp 1)
  rw [mul_zero] at h
  simpa only [sub_self] using! (Real.tendsto_exp_nhds_zero_nhds_one.comp h).sub_const 1

private theorem window_error_small (hq : 1 < q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ξ : ℝ, |ξ| ≤ s ^ (2 / 5 : ℝ) →
      |ξ| ^ 3 * scaledThirdMoment q s ≤ (s ^ (2 / 5 : ℝ)) ^ 3 * scaledThirdMoment q s ∧
      |ξ| ^ 3 * scaledThirdMoment q s ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin, (tendsto_window_thirdMoment hq).eventually_le_const
    zero_lt_one] with s hs h ξ hξ
  have hn : 0 ≤ scaledThirdMoment q s := by
    unfold scaledThirdMoment
    apply tsum_nonneg
    intro p
    split
    · next hp => exact tsum_nonneg (localThirdTerm_nonneg hq hp.1 hs)
    · exact le_rfl
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hξ 3) hn
  exact ⟨hu, hu.trans h⟩

/-- Uniform *relative* approximation throughout the central window. -/
theorem eventually_costChar_central (hq : 1 < q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ξ : ℝ, |ξ| ≤ s ^ (2 / 5 : ℝ) →
      ‖costChar q s ξ * (Real.exp (ξ ^ 2 / 2 * charVariance q s) : ℂ) - 1‖ ≤ centralError q s := by
  filter_upwards [self_mem_nhdsWithin, window_error_small hq] with s hs h ξ hξ
  obtain ⟨hu, hb⟩ := h ξ hξ
  refine (costChar_gaussian_comparison hq hs hb).trans ?_
  exact sub_le_sub (Real.exp_monotone (mul_le_mul_of_nonneg_left hu (by positivity))) le_rfl

private theorem undo_relative_bound {z w : ℂ} {a e : ℝ}
    (h : ‖z * (Real.exp a : ℂ) - w‖ ≤ e) :
    ‖z - w * (Real.exp (-a) : ℂ)‖ ≤ e * Real.exp (-a) := by
  have hc : (Real.exp a : ℂ) * (Real.exp (-a) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have he : z - w * (Real.exp (-a) : ℂ) =
      (z * (Real.exp a : ℂ) - w) * (Real.exp (-a) : ℂ) := by
    rw [sub_mul, mul_assoc, hc, mul_one]
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

theorem eventually_normalized_costChar (hq : 1 < q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x : ℝ, |x| ≤ s ^ (2 / 5 : ℝ) * Real.sqrt (charVariance q s) →
      ‖costChar q s (x / Real.sqrt (charVariance q s)) - (Real.exp (-(x ^ 2 / 2)) : ℂ)‖ ≤
        centralError q s * Real.exp (-(x ^ 2 / 2)) := by
  filter_upwards [self_mem_nhdsWithin, eventually_costChar_central hq] with s hs h x hx
  have hv := charVariance_pos hq hs
  have hr := Real.sqrt_pos.mpr hv
  have hξ : |x / Real.sqrt (charVariance q s)| ≤ s ^ (2 / 5 : ℝ) := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    exact hx
  have he : (x / Real.sqrt (charVariance q s)) ^ 2 / 2 * charVariance q s = x ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt hv.le]
    field_simp
  have hu := undo_relative_bound (h _ hξ)
  rwa [one_mul, he] at hu

theorem tendsto_normalized_costChar (hq : 1 < q) (x : ℝ) :
    Tendsto (fun s => costChar q s (x / Real.sqrt (charVariance q s))) (𝓝[>] 0)
      (𝓝 (Real.exp (-(x ^ 2 / 2)) : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (tendsto_centralError hq).mul_const (Real.exp (-(x ^ 2 / 2)))
  rw [zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_normalized_costChar hq,
    (tendsto_window_sqrt_scaledVariance hq).eventually_ge_atTop |x|] with s hs hx
  exact hs x hx

/-! ## Central comparison with the joint event

At a restricted prime compare the marked factor with the product of its
mass and the unrestricted factor. The difference costs at most a constant
times `|ξ| s localMean`. We only sum that error over the restricted primes.
This comparison never divides by the probability of the event.
-/

private theorem norm_gatedLocalChar_le (hq : 1 < q) (hp : q < p) (hs : 0 < s)
    (hA : IsCharGate A) (ξ : ℝ) : ‖gatedLocalChar q p s ξ (A p)‖ ≤ 1 :=
  (hasSum_gatedLocalChar hq hp hs hA ξ).norm_le_of_bounded (hasSum_localMass hq hp hs)
    (gated_term_le hq hp hs hA ξ)

private theorem gated_local_difference (hq : 1 < q) (hp : q < p) (hs : 0 < s)
    (hA : IsCharGate A) (ξ : ℝ) :
    ‖gatedLocalChar q p s ξ (A p) - gatedLocalChar q p s 0 (A p)‖ ≤
      4 * |ξ| * (s * localMean q p s) := by
  have h := (hasSum_gatedLocalChar hq hp hs hA ξ).sub (hasSum_gatedLocalChar hq hp hs hA 0)
  have hm := (((hasSum_localMean hq hp hs).mul_left s).add
    ((hasSum_localMass hq hp hs).mul_left (s * localMean q p s))).mul_left (2 * |ξ|)
  rw [show 2 * |ξ| * (s * localMean q p s + s * localMean q p s * 1) =
      4 * |ξ| * (s * localMean q p s) by ring] at hm
  refine h.norm_le_of_bounded hm fun j => ?_
  have hc := primeExponentCost_nonneg hq hp j
  have hμ := localMean_pos hq hp hs
  have hmj := (localMass_pos hq hp hs j).le
  have hc' : |centeredCost q p s j| ≤ s * primeExponentCost q p j + s * localMean q p s := by
    unfold centeredCost
    rw [abs_sub_le_iff]
    constructor <;> linarith only [mul_nonneg hs.le hc, mul_pos hs hμ]
  have he := norm_charPhase_sub_one (ξ * centeredCost q p s j)
  rw [abs_mul, ← mul_assoc] at he
  have he' := he.trans (mul_le_mul_of_nonneg_left hc' (by positivity))
  rw [localCharTerm, localCharTerm, zero_mul, charPhase_zero, ← mul_sub, ← mul_sub,
    norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hmj,
    Real.norm_of_nonneg ((hA p).2 j).1]
  refine (mul_le_of_le_one_left (by positivity) ((hA p).2 j).2).trans ?_
  refine (mul_le_mul_of_nonneg_left he' hmj).trans_eq ?_
  ring

private theorem gated_relative_bound (hq : 1 < q) (hp : q < p) (hs : 0 < s)
    (hA : IsCharGate A) (hb : localCubic q p s ξ ≤ 1) :
    ‖gatedLocalChar q p s ξ (A p) * (Real.exp (localQuadratic q p s ξ) : ℂ) -
      gatedLocalChar q p s 0 (A p)‖ ≤ 5 * Real.exp 1 * localCubic q p s ξ +
        8 * Real.exp 1 * |ξ| * (s * localMean q p s) := by
  let z := gatedLocalChar q p s ξ (A p)
  let c := gatedLocalChar q p s 0 (A p)
  let f := localChar q p s ξ
  let E : ℂ := Real.exp (localQuadratic q p s ξ)
  have hc : ‖c‖ ≤ 1 := norm_gatedLocalChar_le hq hp hs hA 0
  have h1 : ‖z - c‖ ≤ 4 * |ξ| * (s * localMean q p s) :=
    gated_local_difference hq hp hs hA ξ
  have h2 : ‖f - 1‖ ≤ 4 * |ξ| * (s * localMean q p s) := by
    simpa only [gatedLocalChar_one, localChar_zero hq hp hs] using!
      gated_local_difference hq hp hs unitGate ξ
  have h3 : ‖z - c * f‖ ≤ 8 * |ξ| * (s * localMean q p s) := by
    rw [show z - c * f = (z - c) - c * (f - 1) by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    linarith only [h1, (mul_le_of_le_one_left (norm_nonneg _) hc).trans h2]
  have h4 : ‖E‖ ≤ Real.exp 1 := by
    unfold E
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_monotone (localQuadratic_small hq hp hs hb).1
  have h5 : ‖f * E - 1‖ ≤ 5 * Real.exp 1 * localCubic q p s ξ :=
    local_relative_bound hq hp hs hb
  change ‖z * E - c‖ ≤ _
  rw [show z * E - c = c * (f * E - 1) + (z - c * f) * E by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hc).trans h5)
    ((mul_le_mul h3 h4 (norm_nonneg _) ((norm_nonneg _).trans h3)).trans_eq (by ring))

private def gateLoad (q : ℕ) (J : Finset ℕ) (s x : ℝ) (p : ℕ) : ℝ :=
  if (q < p ∧ p.Prime) ∧ (p ∈ J ∨ extremeCutoff q s x < (p : ℝ)) then
    s * localMean q p s else 0

private theorem gateLoad_nonneg (hq : 1 < q) (hs : 0 < s) (J : Finset ℕ) (x : ℝ) (p : ℕ) :
    0 ≤ gateLoad q J s x p := by
  unfold gateLoad
  split
  · next hp => exact (mul_pos hs (localMean_pos hq hp.1.1 hs)).le
  · exact le_rfl

private theorem summable_gateLoad (hq : 1 < q) (hs : 0 < s) (J : Finset ℕ) (x : ℝ) :
    Summable (gateLoad q J s x) := by
  refine ((summable_localMean hq hs).mul_left s).of_nonneg_of_le (gateLoad_nonneg hq hs J x) ?_
  intro p
  unfold gateLoad
  by_cases hp : q < p ∧ p.Prime
  · rw [ite_eq_left hp]
    split
    · exact le_rfl
    · exact (mul_pos hs (localMean_pos hq hp.1 hs)).le
  · simp [hp]

private theorem joint_prime_comparison (hq : 1 < q) (hs : 0 < s)
    (hb : |ξ| ^ 3 * scaledThirdMoment q s ≤ 1) (J : Finset ℕ) (x : ℝ)
    {u : ℕ → ℝ} (hu : ∀ p ∈ J, 0 ≤ u p) (p : ℕ) :
    let A := jointGate q s x J u
    ‖gatedPrimeChar q s ξ A p * (Real.exp (primeQuadratic q s ξ p) : ℂ) -
      gatedPrimeChar q s 0 A p‖ ≤ 5 * Real.exp 1 * primeCubic q s ξ p +
        8 * Real.exp 1 * |ξ| * gateLoad q J s x p := by
  dsimp only [gatedPrimeChar, primeQuadratic, primeCubic, gateLoad]
  by_cases hp : q < p ∧ p.Prime
  · simp only [ite_eq_left hp]
    have hb' := (localCubic_le_sum hq hs hp ξ).trans hb
    by_cases h : p ∈ J ∨ extremeCutoff q s x < (p : ℝ)
    · rw [ite_eq_left (And.intro hp h)]
      exact gated_relative_bound hq hp.1 hs (isCharGate_jointGate q s x J hu) hb'
    · have hf : jointGate q s x J u p = fun _ => 1 := by
        funext j
        simp [jointGate, (not_or.mp h).1, (not_or.mp h).2]
      rw [ite_eq_right (fun H => h H.2), hf, gatedLocalChar_one, gatedLocalChar_one,
        localChar_zero hq hp.1 hs, mul_zero, add_zero]
      exact local_relative_bound hq hp.1 hs hb'
  · simp [hp]

private theorem joint_product_comparison (hq : 1 < q) (hs : 0 < s)
    (hb : |ξ| ^ 3 * scaledThirdMoment q s ≤ 1) (J : Finset ℕ) (x : ℝ)
    {u : ℕ → ℝ} (hu : ∀ p ∈ J, 0 ≤ u p) :
    let A := jointGate q s x J u
    ‖gatedCostChar q s ξ A * (Real.exp (ξ ^ 2 / 2 * charVariance q s) : ℂ) -
      gatedCostChar q s 0 A‖ ≤ Real.exp (5 * Real.exp 1 * (|ξ| ^ 3 * scaledThirdMoment q s) +
        8 * Real.exp 1 * |ξ| * ∑' p, gateLoad q J s x p) - 1 := by
  have hA := isCharGate_jointGate q s x J hu
  exact hasProd_comparison
    ((hasProd_gatedCostChar hq hs hA ξ).mul (hasProd_quadratic hq hs ξ))
    (hasProd_gatedCostChar hq hs hA 0)
    (((hasSum_primeCubic hq hs ξ).mul_left (5 * Real.exp 1)).add
      ((summable_gateLoad hq hs J x).hasSum.mul_left (8 * Real.exp 1 * |ξ|)))
    (norm_gatedPrimeChar_le_one hq hs hA 0) (joint_prime_comparison hq hs hb J x hu)

/-! For the central comparison we just need `s^(2/5)` times the load of the
restricted primes to vanish. Estimating the far tail over all integers
gives `O(log(1/s)³)` for this load and needs no prime number theorem. -/

private def linearTail (s w : ℝ) (p : ℕ) : ℝ :=
  if w < (p : ℝ) then (p : ℝ) * Real.exp (-(s * p)) else 0

private theorem linearTail_nonneg (s w : ℝ) (p : ℕ) : 0 ≤ linearTail s w p := by
  unfold linearTail
  split <;> positivity

private theorem hasSum_linearTail (hs : 0 < s) {w : ℝ} (hw : 0 ≤ w) :
    let N := ⌊w⌋₊ + 1
    let r := Real.exp (-s)
    HasSum (linearTail s w) (Real.exp (-(s * N)) * (N * (1 - r)⁻¹ + r / (1 - r) ^ 2)) := by
  intro N r
  have hN : w < (N : ℝ) := (Nat.floor_lt hw).mp (Nat.lt_succ_self _)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hr' : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg (Real.exp_pos _).le]
  have h0 : ∑ i ∈ Finset.range N, linearTail s w i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : i ≤ ⌊w⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [linearTail, ite_eq_right (not_lt.mpr ((Nat.le_floor_iff hw).mp hle))]
  rw [← hasSum_nat_add_iff' N, h0, sub_zero]
  have h := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left (N : ℝ)
  refine (((h.add (hasSum_coe_mul_geometric_of_norm_lt_one hr')).mul_left
    (Real.exp (-(s * N))))).congr_fun fun j => ?_
  have hN' : w < (↑(j + N) : ℝ) := hN.trans_le (Nat.cast_le.mpr (Nat.le_add_left N j))
  rw [linearTail, ite_eq_left hN', Nat.cast_add, show -(s * ((j : ℝ) + N)) =
    -(s * N) + j * (-s) by ring, Real.exp_add, Real.exp_nat_mul]
  unfold r
  ring

private theorem tail_geometric_bound (hs : 0 < s) (h1 : s ≤ 1) :
    (1 - Real.exp (-s))⁻¹ ≤ 2 / s := by
  have h0 := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  rw [← one_div, div_le_div_iff₀ h0 hs, one_mul, Real.exp_neg]
  have hl := one_div_le_one_div_of_le (show 0 < s + 1 by positivity) (Real.add_one_le_exp s)
  rw [one_div, one_div] at hl
  have h : s ≤ 2 * (1 - (s + 1)⁻¹) := by
    field_simp
    nlinarith
  linarith only [hl, h]

private theorem linearTail_bound (hs : 0 < s) (hs1 : s ≤ 1) {w : ℝ} (hw : 0 ≤ w)
    (hL : 1 ≤ Real.log (1 / s)) (hw' : s * w ≤ 3 * Real.log (1 / s)) :
    (∑' p, linearTail s w p) ≤ Real.exp (-(s * w)) * (12 * Real.log (1 / s) / s ^ 2) := by
  let N := ⌊w⌋₊ + 1
  let r := Real.exp (-s)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hN : w < (N : ℝ) := (Nat.floor_lt hw).mp (Nat.lt_succ_self _)
  have hN' : (N : ℝ) ≤ 4 * Real.log (1 / s) / s := by
    rw [le_div_iff₀ hs]
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left (Nat.floor_le hw) hs.le, hs1, hL, hw']
  have hi : (1 - r)⁻¹ ≤ 2 / s := tail_geometric_bound hs hs1
  have hi0 := (inv_pos.mpr (sub_pos.mpr hr)).le
  have hu : r / (1 - r) ^ 2 ≤ (2 / s) ^ 2 := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) hr.le).trans (pow_le_pow_left₀ hi0 hi 2)
  have hL' := zero_lt_one.trans_le hL
  rw [(hasSum_linearTail hs hw).tsum_eq]
  have he := Real.exp_monotone (neg_le_neg (mul_le_mul_of_nonneg_left hN.le hs.le))
  refine mul_le_mul he ?_ (add_nonneg (by positivity) (by positivity)) (Real.exp_pos _).le
  refine (add_le_add (mul_le_mul hN' hi hi0 (by positivity)) hu).trans ?_
  field_simp
  linarith only [hL]

private theorem exp_extremeCutoff (q : ℕ) (x : ℝ) (hs : 0 < s) (hL : 0 < Real.log (1 / s)) :
    Real.exp (-(s * extremeCutoff q s x)) =
      s ^ 2 * Real.log (1 / s) ^ 2 * Real.exp (-(Real.log (Real.log q) + x)) := by
  have he : Real.exp (-Real.log (1 / s)) = s := by
    rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  rw [extremeCutoff, mul_div_cancel₀ _ hs.ne',
    show -(2 * Real.log (1 / s) - 2 * Real.log (Real.log (1 / s)) + Real.log (Real.log q) + x) =
      (-Real.log (1 / s) + -Real.log (1 / s)) +
      (Real.log (Real.log (1 / s)) + Real.log (Real.log (1 / s))) +
      -(Real.log (Real.log q) + x) by ring]
  simp only [Real.exp_add, he, Real.exp_log hL, pow_two]

private def fixedBound (q : ℕ) (J : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ J then (2 + 1 / Real.log q) * p else 0

private def tailConstant (q : ℕ) : ℝ :=
  Real.exp 1 / costStep q (q + 1) * (2 + 1 / Real.log q)

private theorem tailConstant_pos (hq : 1 < q) : 0 < tailConstant q := by
  have hc := costStep_pos hq (Nat.lt_succ_self q)
  have hl : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  unfold tailConstant
  positivity

private theorem gateLoad_le (hq : 1 < q) (hs : 0 < s) (hs1 : s ≤ 1)
    (J : Finset ℕ) {x : ℝ} (hw : 1 ≤ s * extremeCutoff q s x) (p : ℕ) :
    gateLoad q J s x p ≤
      fixedBound q J p + tailConstant q * linearTail s (extremeCutoff q s x) p := by
  have hl : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hf : 0 ≤ fixedBound q J p := by unfold fixedBound; split <;> positivity
  have ht := mul_nonneg (tailConstant_pos hq).le (linearTail_nonneg s (extremeCutoff q s x) p)
  unfold gateLoad
  split
  · next h =>
    have hp := h.1.1
    rw [localMean, mul_left_comm]
    rcases h.2 with hJ | htail
    · refine le_trans ?_ (le_add_of_nonneg_right ht)
      have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast (hq.trans hp).le
      rw [fixedBound, ite_eq_left hJ]
      exact (mul_le_of_le_one_left (mul_pos hs (activeMean_pos hq hp hs)).le
        (activity_lt_one hq hp hs).le).trans (scaled_activeMean_le hq hp hs hp'
          (mul_le_of_le_one_left (Nat.cast_nonneg _) hs1))
    · refine le_trans ?_ (le_add_of_nonneg_left hf)
      have hmin := costStep_pos hq (Nat.lt_succ_self q)
      have hsp := hw.trans (mul_le_mul_of_nonneg_left htail.le hs.le)
      have hm := scaled_activeMean_le hq hp hs hsp le_rfl
      have hw' := (activity_le_weight hq hp hs).trans (weight_le_exp hq hp hs le_rfl)
      rw [neg_mul] at hw'
      have hw'' := hw'.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Real.exp_monotone hs1) (by positivity)) (Real.exp_pos _).le)
      refine (mul_le_mul hw'' hm (mul_pos hs (activeMean_pos hq hp hs)).le
        (by positivity)).trans_eq ?_
      rw [tailConstant, linearTail, ite_eq_left htail]
      field_simp
  · exact add_nonneg hf ht

private theorem eventually_gateLoad_sum (hq : 1 < q) (J : Finset ℕ) (x : ℝ) :
    ∃ B C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∑' p, gateLoad q J s x p) ≤ B + C * Real.log (1 / s) ^ 3 := by
  let c := Real.log (Real.log q) + x
  refine ⟨∑' p, fixedBound q J p, tailConstant q * 12 * Real.exp (-c), ?_⟩
  have hs1 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const zero_lt_one
  filter_upwards [self_mem_nhdsWithin, hs1, eventually_dampingTop_le_extremeCutoff q x,
    tendsto_logReciprocal.eventually_ge_atTop 2, tendsto_logReciprocal.eventually_ge_atTop c]
    with s hs h1 hw hL hc
  have hs' : 0 < s := hs
  have hL' : 1 ≤ Real.log (1 / s) := by linarith
  have hlow : 1 ≤ s * extremeCutoff q s x := by
    unfold dampingTop at hw
    linarith only [hL, (div_le_iff₀ hs').mp hw]
  have hw0 : 0 ≤ extremeCutoff q s x := by
    exact (div_nonneg (show 0 ≤ 1 / 2 * Real.log (1 / s) by linarith) hs'.le).trans hw
  have hhigh : s * extremeCutoff q s x ≤ 3 * Real.log (1 / s) := by
    rw [extremeCutoff, mul_div_cancel₀ _ hs'.ne']
    unfold c at hc
    linarith only [hc, Real.log_nonneg hL']
  have hf : Summable (fixedBound q J) :=
    summable_of_ne_finset_zero (s := J) fun p hp => by rw [fixedBound, ite_eq_right hp]
  have ht := (hasSum_linearTail hs' hw0).summable.mul_left (tailConstant q)
  refine ((summable_gateLoad hq hs J x).tsum_le_tsum (gateLoad_le hq hs h1 J hlow)
    (hf.add ht)).trans ?_
  rw [hf.tsum_add ht, tsum_mul_left]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (linearTail_bound hs h1 hw0 hL' hhigh)
    (tailConstant_pos hq).le).trans_eq ?_)
  rw [exp_extremeCutoff q x hs (zero_lt_one.trans_le hL')]
  unfold c
  field_simp

private theorem tendsto_window_load (hq : 1 < q) (J : Finset ℕ) (x : ℝ) :
    Tendsto (fun s : ℝ => s ^ (2 / 5 : ℝ) * ∑' p, gateLoad q J s x p) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, C, h⟩ := eventually_gateLoad_sum hq J x
  have hr : Tendsto (fun s : ℝ => s ^ (2 / 5 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [Real.zero_rpow (by norm_num : (2 / 5 : ℝ) ≠ 0)] using
      hid.rpow_const (p := (2 / 5 : ℝ)) (.inr (by norm_num))
  have hl := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 2 / 15)).neg.pow 3
  have hlim := (hr.mul_const B).add (hl.const_mul C)
  rw [zero_mul, neg_zero, zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (tsum_nonneg (gateLoad_nonneg hq hs J x))
  · filter_upwards [self_mem_nhdsWithin, h] with s hs hu
    have hs' : 0 < s := hs
    refine (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hs'.le (2 / 5 : ℝ))).trans_eq ?_
    rw [one_div, Real.log_inv, ← neg_mul (Real.log s) (s ^ (2 / 15 : ℝ)), mul_pow,
      ← Real.rpow_mul_natCast hs'.le, show (2 / 15 : ℝ) * ↑(3 : ℕ) = 2 / 5 by norm_num]
    ring

/-- Fourier transform with the Section 7 exponent event inserted. Its value
at zero is the corresponding product of local event probabilities. -/
def jointCostChar (q : ℕ) (J : Finset ℕ) (x : ℝ) (u : ℕ → ℝ) (s ξ : ℝ) : ℂ :=
  gatedCostChar q s ξ (jointGate q s x J u)

theorem hasProd_jointCostChar_zero (hq : 1 < q) (hs : 0 < s) (J : Finset ℕ) (x : ℝ)
    {u : ℕ → ℝ} (hu : ∀ p ∈ J, 0 ≤ u p) :
    HasProd (fun p : ℕ => if q < p ∧ p.Prime then
      ((∑' j, jointGate q s x J u p j * localMass q p s j : ℝ) : ℂ) else 1)
      (jointCostChar q J x u s 0) := by
  refine (hasProd_gatedCostChar hq hs (isCharGate_jointGate q s x J hu) 0).congr_fun fun p => ?_
  simp only [gatedPrimeChar, gatedLocalChar, Complex.ofReal_tsum, Complex.ofReal_mul,
    localCharTerm, zero_mul, charPhase_zero, mul_one]

theorem eventually_jointCostChar_central (hq : 1 < q) (J : Finset ℕ) (x : ℝ)
    {u : ℕ → ℝ} (hu : ∀ p ∈ J, 0 ≤ u p) :
    ∃ err : ℝ → ℝ, Tendsto err (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ξ : ℝ, |ξ| ≤ s ^ (2 / 5 : ℝ) →
        ‖jointCostChar q J x u s ξ * (Real.exp (ξ ^ 2 / 2 * charVariance q s) : ℂ) -
          jointCostChar q J x u s 0‖ ≤ err s := by
  let err := fun s : ℝ => Real.exp
    (5 * Real.exp 1 * ((s ^ (2 / 5 : ℝ)) ^ 3 * scaledThirdMoment q s) +
      8 * Real.exp 1 * (s ^ (2 / 5 : ℝ) * ∑' p, gateLoad q J s x p)) - 1
  refine ⟨err, ?_, ?_⟩
  · have h := ((tendsto_window_thirdMoment hq).const_mul (5 * Real.exp 1)).add
      ((tendsto_window_load hq J x).const_mul (8 * Real.exp 1))
    rw [mul_zero, mul_zero, add_zero] at h
    simpa only [sub_self] using! (Real.tendsto_exp_nhds_zero_nhds_one.comp h).sub_const 1
  · filter_upwards [self_mem_nhdsWithin, window_error_small hq] with s hs h ξ hξ
    obtain ⟨h1, h2⟩ := h ξ hξ
    refine (joint_product_comparison hq hs h2 J x hu).trans ?_
    unfold err
    refine sub_le_sub (Real.exp_monotone (add_le_add
      (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_)) le_rfl
    rw [mul_assoc (8 * Real.exp 1)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξ
      (tsum_nonneg (gateLoad_nonneg hq hs J x))) (by positivity)

theorem tendsto_normalized_jointCostChar (hq : 1 < q) (J : Finset ℕ) (x : ℝ)
    {u : ℕ → ℝ} (hu : ∀ p ∈ J, 0 ≤ u p) (z : ℝ) :
    Tendsto (fun s => jointCostChar q J x u s (z / Real.sqrt (charVariance q s)) -
      jointCostChar q J x u s 0 * (Real.exp (-(z ^ 2 / 2)) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨err, he, hc⟩ := eventually_jointCostChar_central hq J x hu
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := he.mul_const (Real.exp (-(z ^ 2 / 2)))
  rw [zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [self_mem_nhdsWithin, hc,
    (tendsto_window_sqrt_scaledVariance hq).eventually_ge_atTop |z|] with s hs hcentral hz
  have hv := charVariance_pos hq hs
  have hr := Real.sqrt_pos.mpr hv
  have hξ : |z / Real.sqrt (charVariance q s)| ≤ s ^ (2 / 5 : ℝ) := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    exact hz
  have hquad : (z / Real.sqrt (charVariance q s)) ^ 2 / 2 * charVariance q s = z ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt hv.le]
    field_simp
  have hb := undo_relative_bound (hcentral _ hξ)
  rwa [hquad] at hb

/-! ## Specialization to the unique saddle -/

theorem saddle_costChar_estimates (hq : 1 < q) :
    Tendsto (fun y => centralError q (saddle q y)) atTop (𝓝 0) ∧
      ((fun y => middleError (saddle q y)) =o[atTop]
        fun y => 1 / Real.sqrt (charVariance q (saddle q y))) ∧
      ∀ᶠ y in atTop, ∀ ξ : ℝ, let s := saddle q y
        (|ξ| ≤ s ^ (2 / 5 : ℝ) →
          ‖costChar q s ξ * (Real.exp (ξ ^ 2 / 2 * charVariance q s) : ℂ) - 1‖ ≤
            centralError q s) ∧
        (|ξ| ≤ s ^ (-(1 / 2) : ℝ) →
          ‖costChar q s ξ‖ ≤ Real.exp (-(dampingRate * min (ξ ^ 2) 1 / s))) ∧
        (s ^ (2 / 5 : ℝ) ≤ |ξ| → |ξ| ≤ s ^ (-(1 / 2) : ℝ) →
          ‖costChar q s ξ‖ ≤ middleError s) := by
  have ht := tendsto_saddle_atTop hq
  refine ⟨(tendsto_centralError hq).comp ht, (middleError_isLittleO hq).comp_tendsto ht, ?_⟩
  filter_upwards [ht.eventually (eventually_costChar_central hq),
    ht.eventually (eventually_costChar_damping hq), ht.eventually (eventually_costChar_middle hq)]
    with y hc hd hm ξ
  exact ⟨hc ξ, hd ξ, hm ξ⟩

/-! ## A single integrable majorant for the three frequency regions

With `R = √V`, the central estimate gives Gaussian decay in `z = R ξ`.
In the middle region `(1 + z²)` grows at most as a constant times `s⁻³`,
which the exponential damping absorbs. In the outer region `z² ≤ ξ⁶`.
Thus six powers of decay of the Fourier transform suffice.
-/

open MeasureTheory
open scoped FourierTransform SchwartzMap

theorem measurable_gatedCostChar (q : ℕ) (s : ℝ) (A : ℕ → ℕ → ℝ) :
    Measurable (fun ξ => gatedCostChar q s ξ A) := by
  apply Measurable.tprod (f := fun p ξ => gatedPrimeChar q s ξ A p)
  intro p
  by_cases hp : q < p ∧ p.Prime
  · simp only [gatedPrimeChar, ite_eq_left hp, gatedLocalChar]
    apply Measurable.tsum (f := fun j ξ => (A p j : ℂ) * localCharTerm q p s ξ j)
    intro j
    apply Continuous.measurable
    unfold localCharTerm charPhase
    fun_prop
  · simp only [gatedPrimeChar, ite_eq_right hp]
    exact measurable_const

theorem measurable_costChar (q : ℕ) (s : ℝ) : Measurable (costChar q s) := by
  simpa only [gatedCostChar_one] using measurable_gatedCostChar q s (fun _ _ => 1)

private structure CharProfile (q : ℕ) (Φ : ℝ → ℝ → ℂ) : Prop where
  measurable : ∀ s, Measurable (Φ s)
  contract : ∀ s, 0 < s → ∀ ξ, ‖Φ s ξ‖ ≤ 1
  central : ∃ err : ℝ → ℝ, Tendsto err (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ξ : ℝ, |ξ| ≤ s ^ (2 / 5 : ℝ) →
      ‖Φ s ξ * (Real.exp (ξ ^ 2 / 2 * charVariance q s) : ℂ) - Φ s 0‖ ≤ err s
  damping : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ξ : ℝ, |ξ| ≤ s ^ (-(1 / 2) : ℝ) →
    ‖Φ s ξ‖ ≤ Real.exp (-(dampingRate * min (ξ ^ 2) 1 / s))
  normalized : ∀ z : ℝ, Tendsto (fun s => Φ s (z / Real.sqrt (charVariance q s)) -
    Φ s 0 * (Real.exp (-(z ^ 2 / 2)) : ℂ)) (𝓝[>] 0) (𝓝 0)

private theorem costProfile (hq : 1 < q) : CharProfile q (costChar q) where
  measurable := measurable_costChar q
  contract := fun _ hs => norm_costChar_le_one hq hs
  central := by
    refine ⟨centralError q, tendsto_centralError hq, ?_⟩
    filter_upwards [self_mem_nhdsWithin, eventually_costChar_central hq] with s hs h
    rwa [costChar_zero hq hs]
  damping := eventually_costChar_damping hq
  normalized := by
    intro z
    refine (tendsto_sub_nhds_zero_iff.mpr (tendsto_normalized_costChar hq z)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [costChar_zero hq hs, one_mul]

private theorem jointProfile (hq : 1 < q) (J : Finset ℕ) (x : ℝ)
    {u : ℕ → ℝ} (hu : ∀ p ∈ J, 0 ≤ u p) : CharProfile q (jointCostChar q J x u) where
  measurable := fun s => measurable_gatedCostChar q s (jointGate q s x J u)
  contract := fun s hs => norm_gatedCostChar_le_one hq hs (isCharGate_jointGate q s x J hu)
  central := eventually_jointCostChar_central hq J x hu
  damping := eventually_jointGate_damping hq x J hu
  normalized := tendsto_normalized_jointCostChar hq J x hu

private theorem eventually_sqrt_le (hq : 1 < q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.sqrt (charVariance q s) ≤ 1 / s := by
  have h := (isLittleO_identity_inv_sqrt_scaledVariance hq).tendsto_div_nhds_zero
  filter_upwards [self_mem_nhdsWithin, h.eventually_le_const zero_lt_one] with s hs hu
  rw [div_div_eq_mul_div, div_one, mul_comm] at hu
  exact (le_div_iff₀ hs).mpr hu

theorem tendsto_sqrt_charVariance (hq : 1 < q) :
    Tendsto (fun s => Real.sqrt (charVariance q s)) (𝓝[>] 0) atTop := by
  refine Real.tendsto_sqrt_atTop.comp (f := charVariance q) ?_
  refine (tendsto_sq_mul_varianceCost_nhdsGT_zero hq).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [charVariance, deriv_deriv_logProduct hq hs]

private theorem tendsto_middleError_cube :
    Tendsto (fun s => (1 / s) ^ 3 * middleError s) (𝓝[>] 0) (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 15).comp
    ((tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 5 : ℝ) < 0)).const_mul_atTop
      dampingRate_pos)).div_const (dampingRate ^ 15)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have hc := dampingRate_pos
  simp only [Function.comp_apply, middleError, mul_pow]
  rw [← Real.rpow_mul_natCast hs'.le,
    show -(1 / 5 : ℝ) * ↑(15 : ℕ) = -1 * ↑(3 : ℕ) by norm_num,
    Real.rpow_mul_natCast hs'.le, Real.rpow_neg_one]
  field_simp

private theorem gaussian_decay (z : ℝ) :
    (1 + z ^ 2) * Real.exp (-(z ^ 2 / 2)) ≤ 2 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp (z ^ 2 / 2)]

variable {Φ : ℝ → ℝ → ℂ}

private theorem CharProfile.central_decay (hΦ : CharProfile q Φ) (hq : 1 < q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ξ : ℝ, |ξ| ≤ s ^ (2 / 5 : ℝ) →
      (1 + (ξ * Real.sqrt (charVariance q s)) ^ 2) * ‖Φ s ξ‖ ≤ 4 := by
  obtain ⟨err, he, hc⟩ := hΦ.central
  filter_upwards [self_mem_nhdsWithin, hc, he.eventually_le_const zero_lt_one]
    with s hs h h1 ξ hξ
  let a := ξ ^ 2 / 2 * charVariance q s
  have hnorm : ‖Φ s ξ‖ ≤ 2 * Real.exp (-a) := by
    have hd := undo_relative_bound ((h ξ hξ).trans h1)
    have hm : ‖Φ s 0 * (Real.exp (-a) : ℂ)‖ ≤ Real.exp (-a) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (hΦ.contract s hs 0)
    rw [← sub_add_cancel (Φ s ξ) (Φ s 0 * (Real.exp (-a) : ℂ))]
    exact (norm_add_le _ _).trans ((add_le_add hd hm).trans_eq (by unfold a; ring))
  have ha : a = (ξ * Real.sqrt (charVariance q s)) ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt (charVariance_pos hq hs).le]
    unfold a
    ring
  rw [ha] at hnorm
  refine (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans ?_
  linarith only [gaussian_decay (ξ * Real.sqrt (charVariance q s))]

private theorem CharProfile.decay (hΦ : CharProfile q Φ) (hq : 1 < q) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ ξ : ℝ,
      (1 + (ξ * Real.sqrt (charVariance q s)) ^ 2) * ‖Φ s ξ‖ ≤ 4 * (1 + ξ ^ 6) := by
  have hs1 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_le_const zero_lt_one
  filter_upwards [self_mem_nhdsWithin, hs1, eventually_sqrt_le hq, hΦ.central_decay hq,
    hΦ.damping, tendsto_middleError_cube.eventually_le_const zero_lt_one]
    with s hs h1 hr hc hd he ξ
  have hs' : 0 < s := hs
  have hx6 : 0 ≤ ξ ^ 6 := by positivity
  rcases le_total |ξ| (s ^ (2 / 5 : ℝ)) with hξ | hξ
  · exact (hc ξ hξ).trans (by linarith)
  have hsq : (s ^ (-(1 / 2) : ℝ)) ^ 2 = 1 / s := by
    rw [← Real.rpow_mul_natCast hs'.le,
      show -(1 / 2 : ℝ) * ↑(2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  rw [mul_pow]
  rcases le_total |ξ| (s ^ (-(1 / 2) : ℝ)) with hy | hy
  · have hw : ξ ^ 2 ≤ 1 / s := by
      rw [← hsq, ← sq_abs ξ]
      exact pow_le_pow_left₀ (abs_nonneg _) hy _
    have hm : ξ ^ 2 * Real.sqrt (charVariance q s) ^ 2 ≤ (1 / s) ^ 3 := by
      rw [pow_succ' (1 / s) 2]
      exact mul_le_mul hw (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2) (sq_nonneg _)
        (by positivity)
    have hb := (hd ξ hy).trans (damping_le_middleError hs h1 hξ)
    rw [add_mul, one_mul]
    have hm' := mul_le_mul hm hb (norm_nonneg _) (by positivity)
    linarith only [hΦ.contract s hs ξ, hm'.trans he, hx6]
  · have hw : 1 / s ≤ ξ ^ 2 := by
      rw [← hsq, ← sq_abs ξ]
      exact pow_le_pow_left₀ (by positivity) hy _
    have hm := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr.trans hw) 2) (sq_nonneg ξ)
    refine (mul_le_of_le_one_right (by positivity) (hΦ.contract s hs ξ)).trans ?_
    linarith only [hm, hx6]

/-! ## Fourier inversion and Gaussian normalization

Mathlib uses cycles rather than angular frequencies. We rescale the
transform so that the inverse integral pairs with `charPhase (ξ * x)`
and has factor `1 / (2π)`.
-/

def angularFourier (g : 𝓢(ℝ, ℂ)) (ξ : ℝ) : ℂ := 𝓕 g (ξ / (2 * Real.pi))

theorem continuous_angularFourier (g : 𝓢(ℝ, ℂ)) : Continuous (angularFourier g) :=
  (𝓕 g).continuous.comp (continuous_id.div_const _)

theorem integrable_angularFourier (g : 𝓢(ℝ, ℂ)) : Integrable (angularFourier g) :=
  (𝓕 g).integrable.comp_div Real.two_pi_pos.ne'

theorem angularFourier_zero (g : 𝓢(ℝ, ℂ)) : angularFourier g 0 = ∫ x, g x := by
  simp [angularFourier, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]

theorem angularFourier_inverse (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∫ ξ, angularFourier g ξ * charPhase (ξ * x)) = ((2 * Real.pi : ℝ) : ℂ) * g x := by
  let f := fun v : ℝ => 𝓕 g v * charPhase (2 * Real.pi * v * x)
  have h : (∫ v, f v) = g x := by
    calc
      _ = 𝓕⁻ (𝓕 g) x := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
          Real.fourier_real_eq_integral_exp_smul]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        dsimp only
        rw [show -2 * Real.pi * v * -x = 2 * Real.pi * v * x by ring, smul_eq_mul, mul_comm]
        rfl
      _ = g x := by rw [FourierTransform.fourierInv_fourier_eq]
  have he : (fun ξ => angularFourier g ξ * charPhase (ξ * x)) =
      fun ξ => f (ξ / (2 * Real.pi)) := by
    funext ξ
    simp only [f, angularFourier, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  rw [he, Measure.integral_comp_div, abs_of_pos Real.two_pi_pos, h, Complex.real_smul]

private theorem angularFourier_decay (g : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, ∀ ξ : ℝ, (1 + ξ ^ 6) * ‖angularFourier g ξ‖ ≤ C := by
  let c := 2 * Real.pi
  have hc : 0 < c := Real.two_pi_pos
  refine ⟨SchwartzMap.seminorm ℝ 0 0 (𝓕 g) + c ^ 6 * SchwartzMap.seminorm ℝ 6 0 (𝓕 g),
    fun ξ => ?_⟩
  have h : c ^ 6 * ‖ξ / c‖ ^ 6 = ξ ^ 6 := by
    rw [← mul_pow, Real.norm_eq_abs, abs_div, abs_of_pos hc, mul_div_cancel₀ _ hc.ne',
      show (6 : ℕ) = 2 * 3 by decide, pow_mul, sq_abs, ← pow_mul]
  rw [add_mul, one_mul, ← h, mul_assoc]
  exact add_le_add (SchwartzMap.norm_le_seminorm ℝ (𝓕 g) (ξ / c))
    (mul_le_mul_of_nonneg_left (SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 g) 6 (ξ / c))
      (by positivity))

private def normalKernel (z : ℝ) : ℂ := Real.exp (-(z ^ 2 / 2))

private theorem integral_normalKernel :
    (∫ z, normalKernel z) = (Real.sqrt (2 * Real.pi) : ℂ) := by
  unfold normalKernel
  rw [integral_complex_ofReal]
  simp_rw [show ∀ z : ℝ, -(z ^ 2 / 2) = -(1 / 2 : ℝ) * z ^ 2 from fun z => by ring]
  rw [integral_gaussian, show Real.pi / (1 / 2) = 2 * Real.pi by ring]

private theorem CharProfile.integrand_limit (hΦ : CharProfile q Φ) (hq : 1 < q)
    (g : 𝓢(ℝ, ℂ)) (z : ℝ) :
    Tendsto (fun s => angularFourier g (z / Real.sqrt (charVariance q s)) *
      Φ s (z / Real.sqrt (charVariance q s)) -
        angularFourier g 0 * Φ s 0 * normalKernel z) (𝓝[>] 0) (𝓝 0) := by
  let ξ := fun s => z / Real.sqrt (charVariance q s)
  have hf := ((continuous_angularFourier g).continuousAt.tendsto.comp
    ((tendsto_sqrt_charVariance hq).const_div_atTop z)).sub_const (angularFourier g 0)
  rw [sub_self] at hf
  have ht : Tendsto (fun s => (angularFourier g (ξ s) - angularFourier g 0) * Φ s (ξ s))
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_zero_iff_norm_tendsto_zero.mp hf)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hΦ.contract s hs _)
  have h := ht.add ((hΦ.normalized z).const_mul (angularFourier g 0))
  rw [mul_zero, add_zero] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  unfold ξ normalKernel
  ring

private theorem CharProfile.integrand_bound (hΦ : CharProfile q Φ) (hq : 1 < q)
    (g : 𝓢(ℝ, ℂ)) {C : ℝ} (hb : ∀ ξ : ℝ, (1 + ξ ^ 6) * ‖angularFourier g ξ‖ ≤ C) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z : ℝ,
      ‖angularFourier g (z / Real.sqrt (charVariance q s)) *
        Φ s (z / Real.sqrt (charVariance q s))‖ ≤ 4 * C * (1 + z ^ 2)⁻¹ ∧
      ‖angularFourier g 0 * Φ s 0 * normalKernel z‖ ≤ 2 * C * (1 + z ^ 2)⁻¹ := by
  have h0 : ‖angularFourier g 0‖ ≤ C := by simpa using hb 0
  filter_upwards [self_mem_nhdsWithin, hΦ.decay hq] with s hs hd z
  let ξ := z / Real.sqrt (charVariance q s)
  have hr := (Real.sqrt_pos.mpr (charVariance_pos hq hs)).ne'
  have hdec := hd ξ
  rw [show ξ * Real.sqrt (charVariance q s) = z from div_mul_cancel₀ _ hr] at hdec
  constructor
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), norm_mul]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hdec
      (norm_nonneg (angularFourier g ξ))).trans ?_)
    · unfold ξ
      ring
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb ξ) (by norm_num)
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), norm_mul, norm_mul,
      normalKernel, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h := (mul_le_of_le_one_right (norm_nonneg (angularFourier g 0))
      (hΦ.contract s hs 0)).trans h0
    refine le_trans (le_of_eq ?_) (mul_le_mul (gaussian_decay z) h (by positivity) (by norm_num))
    ring

private theorem CharProfile.integral_limit (hΦ : CharProfile q Φ) (hq : 1 < q)
    (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun s => (Real.sqrt (charVariance q s) : ℂ) *
        (∫ ξ, angularFourier g ξ * Φ s ξ) -
      (∫ z, g z) * Φ s 0 * (Real.sqrt (2 * Real.pi) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hb⟩ := angularFourier_decay g
  let R := fun s => Real.sqrt (charVariance q s)
  let f := fun s z => angularFourier g (z / R s) * Φ s (z / R s)
  let f₀ := fun s z => angularFourier g 0 * Φ s 0 * normalKernel z
  have hm (s : ℝ) : AEStronglyMeasurable (f s) volume := by
    have hv : Measurable (fun z => z / R s) := measurable_id.div_const _
    exact (((continuous_angularFourier g).measurable.comp hv).mul
      ((hΦ.measurable s).comp hv)).aestronglyMeasurable
  have hm₀ (s : ℝ) : AEStronglyMeasurable (f₀ s) volume := by
    apply Continuous.aestronglyMeasurable
    unfold f₀ normalKernel
    fun_prop
  have hbound := hΦ.integrand_bound hq g hb
  have hi := integrable_inv_one_add_sq.const_mul (4 * C)
  have hi₀ := integrable_inv_one_add_sq.const_mul (2 * C)
  have h : Tendsto (fun s => ∫ z, f s z - f₀ s z) (𝓝[>] 0) (𝓝 (∫ _z : ℝ, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun s => (hm s).sub (hm₀ s)) ?_ (hi.add hi₀)
      (Eventually.of_forall (hΦ.integrand_limit hq g))
    filter_upwards [hbound] with s hbs
    exact Eventually.of_forall fun z => (norm_sub_le _ _).trans
      (add_le_add (hbs z).1 (hbs z).2)
  rw [integral_zero] at h
  refine h.congr' ?_
  filter_upwards [hbound] with s hbs
  have hf := hi.mono' (hm s) (Eventually.of_forall fun z => (hbs z).1)
  have hf₀ := hi₀.mono' (hm₀ s) (Eventually.of_forall fun z => (hbs z).2)
  rw [integral_sub hf hf₀]
  have he : (∫ z, f s z) = (R s : ℂ) * (∫ ξ, angularFourier g ξ * Φ s ξ) := by
    have hscale := Measure.integral_comp_div (fun ξ => angularFourier g ξ * Φ s ξ) (R s)
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Complex.real_smul] at hscale
    exact hscale
  rw [he]
  unfold f₀
  rw [integral_const_mul, integral_normalKernel, angularFourier_zero]

def spectralMean (φ : ℝ → ℂ) (g : 𝓢(ℝ, ℂ)) : ℂ :=
  (∫ ξ, angularFourier g ξ * φ ξ) / ((2 * Real.pi : ℝ) : ℂ)

/-- The Fourier pairing is the ordinary weighted sum for any countable
discrete law. The weights need not sum to one, so this includes restrictions. -/
theorem spectralMean_eq_tsum {ι : Type*} [Countable ι] {a : ι → ℝ} (ha : Summable a)
    (U : ι → ℝ) (g : 𝓢(ℝ, ℂ)) :
    spectralMean (fun ξ => ∑' i, (a i : ℂ) * charPhase (ξ * U i)) g =
      ∑' i, (a i : ℂ) * g (U i) := by
  let f := fun i ξ => (a i : ℂ) * (angularFourier g ξ * charPhase (ξ * U i))
  have hn (i : ι) (ξ : ℝ) : ‖f i ξ‖ = ‖a i‖ * ‖angularFourier g ξ‖ := by
    rw [show f i ξ = _ from rfl, norm_mul, norm_mul, norm_charPhase, mul_one, Complex.norm_real]
  have hi (i : ι) : Integrable (f i) := by
    refine ((integrable_angularFourier g).norm.const_mul ‖a i‖).mono' ?_
      (Eventually.of_forall fun ξ => (hn i ξ).le)
    apply Continuous.aestronglyMeasurable
    have h := continuous_angularFourier g
    unfold f charPhase
    fun_prop
  have hs : Summable (fun i => ∫ ξ, ‖f i ξ‖) := by
    simp_rw [hn, integral_const_mul]
    exact ha.norm.mul_right _
  have hsum (ξ : ℝ) : angularFourier g ξ * (∑' i, (a i : ℂ) * charPhase (ξ * U i)) =
      ∑' i, f i ξ := by
    rw [← tsum_mul_left]
    exact tsum_congr fun i => mul_left_comm _ _ _
  have he (i : ι) : (∫ ξ, f i ξ) = ((2 * Real.pi : ℝ) : ℂ) * ((a i : ℂ) * g (U i)) := by
    unfold f
    rw [integral_const_mul, angularFourier_inverse, mul_left_comm]
  unfold spectralMean
  simp_rw [hsum, ← integral_tsum_of_summable_integral_norm hi hs, he]
  rw [tsum_mul_left, mul_div_cancel_left₀ _ (by exact_mod_cast Real.two_pi_pos.ne')]

private theorem CharProfile.schwartz_limit (hΦ : CharProfile q Φ) (hq : 1 < q)
    (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun s => (Real.sqrt (2 * Real.pi * charVariance q s) : ℂ) * spectralMean (Φ s) g -
      (∫ z, g z) * Φ s 0) (𝓝[>] 0) (𝓝 0) := by
  have h := (hΦ.integral_limit hq g).div_const (Real.sqrt (2 * Real.pi) : ℂ)
  rw [zero_div] at h
  have hr := Real.sqrt_pos.mpr Real.two_pi_pos
  have hc : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = ((2 * Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.two_pi_pos.le]
  refine h.congr' (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [Real.sqrt_mul Real.two_pi_pos.le, Complex.ofReal_mul, spectralMean, ← he]
  field_simp

theorem schwartz_fourier_local_limit (hq : 1 < q) (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun s => (Real.sqrt (2 * Real.pi * charVariance q s) : ℂ) *
      spectralMean (costChar q s) g) (𝓝[>] 0) (𝓝 (∫ z, g z)) := by
  refine tendsto_sub_nhds_zero_iff.mp (((costProfile hq).schwartz_limit hq g).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [costChar_zero hq hs, mul_one]

theorem joint_schwartz_fourier_local_limit (hq : 1 < q) (J : Finset ℕ) (x : ℝ)
    {u : ℕ → ℝ} (hu : ∀ p ∈ J, 0 ≤ u p) (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun s => (Real.sqrt (2 * Real.pi * charVariance q s) : ℂ) *
        spectralMean (jointCostChar q J x u s) g -
      (∫ z, g z) * jointCostChar q J x u s 0) (𝓝[>] 0) (𝓝 0) :=
  (jointProfile hq J x hu).schwartz_limit hq g

theorem saddle_schwartz_fourier_local_limit (hq : 1 < q) (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun y => (Real.sqrt (2 * Real.pi * charVariance q (saddle q y)) : ℂ) *
      spectralMean (costChar q (saddle q y)) g) atTop (𝓝 (∫ z, g z)) :=
  (schwartz_fourier_local_limit hq g).comp (tendsto_saddle_atTop hq)

theorem saddle_joint_schwartz_fourier_local_limit (hq : 1 < q) (J : Finset ℕ) (x : ℝ)
    {u : ℕ → ℝ} (hu : ∀ p ∈ J, 0 ≤ u p) (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun y => (Real.sqrt (2 * Real.pi * charVariance q (saddle q y)) : ℂ) *
        spectralMean (jointCostChar q J x u (saddle q y)) g -
      (∫ z, g z) * jointCostChar q J x u (saddle q y) 0) atTop (𝓝 0) :=
  (joint_schwartz_fourier_local_limit hq J x hu g).comp (tendsto_saddle_atTop hq)

#print axioms hasSum_geometricChar
#print axioms norm_geometricChar
#print axioms localChar_eq
#print axioms hasProd_fourierWeight_saddle
#print axioms hasProd_jointCostChar_zero
#print axioms eventually_gatedCostChar_damping
#print axioms saddle_costChar_estimates
#print axioms eventually_jointCostChar_central
#print axioms spectralMean_eq_tsum
#print axioms saddle_schwartz_fourier_local_limit
#print axioms saddle_joint_schwartz_fourier_local_limit

end

end Sidep.PrimeBalance
