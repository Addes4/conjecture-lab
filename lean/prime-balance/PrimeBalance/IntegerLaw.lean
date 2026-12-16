module

public import PrimeBalance.RealCutoff
public import PrimeBalance.Characteristic
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Euler product as a law on integers

Every finite set of positive integers uses only finitely many primes. Summing
over all integers supported on those primes gives a bound for the finite sum,
and hence absolute convergence before we apply the infinite Euler product.
The same bound works for every exponent gate. At frequency zero the unit gate
gives the partition function; dividing out the common factor and phase gives
the centered characteristic function and its Schwartz pairings.
-/

@[expose] public section

namespace Sidep.PrimeBalance

open Finset
open scoped SchwartzMap

noncomputable section

variable {q p m n : ℕ} {s : ℝ} {A : ℕ → ℕ → ℝ}

/-! ## Multiplicativity and the local factors -/

/-- The indicator excludes zero, whose prime support alone would be empty. -/
def integerWeight (q : ℕ) (s : ℝ) : ℕ → ℝ :=
  {m : ℕ | rough q m}.indicator fun m => Real.exp (-(s * cost q m))

theorem integerWeight_of_rough (hm : rough q m) (s : ℝ) :
    integerWeight q s m = Real.exp (-(s * cost q m)) := by
  simp [integerWeight, Set.indicator, hm]

theorem integerWeight_of_not_rough (hm : ¬ rough q m) (s : ℝ) :
    integerWeight q s m = 0 := by
  simp [integerWeight, Set.indicator, hm]

@[simp] theorem integerWeight_zero (q : ℕ) (s : ℝ) : integerWeight q s 0 = 0 :=
  integerWeight_of_not_rough (by simp [rough]) s

theorem integerWeight_one (hq : q.Prime) (s : ℝ) : integerWeight q s 1 = 1 := by
  simp [integerWeight, Set.indicator, rough, cost_eq_sum_primeExponentCost hq]

theorem integerWeight_nonneg (q : ℕ) (s : ℝ) (m : ℕ) : 0 ≤ integerWeight q s m := by
  unfold integerWeight
  exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) m

private theorem cost_factorization (hq : q.Prime) (m : ℕ) :
    cost q m = m.factorization.sum (primeExponentCost q) :=
  cost_eq_sum_primeExponentCost hq m

theorem cost_mul_of_coprime (hq : q.Prime) (hmn : m.Coprime n) :
    cost q (m * n) = cost q m + cost q n := by
  rw [cost_factorization hq (m * n), cost_factorization hq m, cost_factorization hq n,
    Nat.factorization_mul_of_coprime hmn, Finsupp.sum_add_index_of_disjoint]
  exact hmn.disjoint_primeFactors

theorem cost_prime_pow (hq : q.Prime) (hp : p.Prime) (j : ℕ) :
    cost q (p ^ j) = primeExponentCost q p j := by
  rw [cost_factorization hq, hp.factorization_pow]
  exact Finsupp.sum_single_index (primeExponentCost_zero q p)

theorem integerWeight_mul (hq : q.Prime) (s : ℝ) {m n : ℕ} (hmn : m.Coprime n) :
    integerWeight q s (m * n) = integerWeight q s m * integerWeight q s n := by
  have hr : rough q (m * n) ↔ rough q m ∧ rough q n := by
    simp only [rough, hmn.primeFactors_mul, forall_mem_union, Nat.pos_iff_ne_zero, mul_ne_zero_iff]
    exact and_and_and_comm
  by_cases hm : rough q m
  · by_cases hn : rough q n
    · rw [integerWeight_of_rough (hr.mpr ⟨hm, hn⟩),
        integerWeight_of_rough hm, integerWeight_of_rough hn, cost_mul_of_coprime hq hmn,
        mul_add, neg_add, Real.exp_add]
    · rw [integerWeight_of_not_rough (fun h => hn (hr.mp h).2),
        integerWeight_of_not_rough hn, mul_zero]
  · rw [integerWeight_of_not_rough (fun h => hm (hr.mp h).1),
      integerWeight_of_not_rough hm, zero_mul]

/-- A forbidden prime still contributes its exponent-zero term. -/
theorem integerWeight_prime_pow (hq : q.Prime) (hp : p.Prime) (s : ℝ) (j : ℕ) :
    integerWeight q s (p ^ j) =
      if q < p then Real.exp (-(s * primeExponentCost q p j)) else if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · simp [hj, integerWeight_one hq]
  · have hr : rough q (p ^ j) ↔ q < p := by
      rw [rough, Nat.primeFactors_prime_pow hj hp, and_iff_right (pow_pos hp.pos j)]
      simp
    by_cases hqp : q < p <;>
      simp [integerWeight, Set.indicator, hr, hj, hqp, cost_prime_pow hq hp]

private theorem hasSum_integerWeight_prime_pow (hq : q.Prime) (hp : p.Prime) (hs : 0 < s) :
    HasSum (fun j : ℕ => integerWeight q s (p ^ j))
      (if q < p ∧ p.Prime then 1 + weight q p s else 1) := by
  by_cases hqp : q < p
  · rw [ite_eq_left (And.intro hqp hp)]
    refine (hasSum_primeExponentWeight hq.one_lt hqp hs).congr_fun fun j => ?_
    rw [integerWeight_prime_pow hq hp, ite_eq_left hqp]
  · rw [ite_eq_right (fun h : q < p ∧ p.Prime => hqp h.1)]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun j => ?_
    rw [integerWeight_prime_pow hq hp, ite_eq_right hqp]

/-! ## Absolute convergence from finite prime supports -/

theorem sum_integerWeight_le (hq : q.Prime) (hs : 0 < s) (T : Finset ℕ) :
    ∑ m ∈ T, integerWeight q s m ≤ Real.exp (logProduct q s) := by
  let P := T.biUnion Nat.primeFactors
  have hP := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := integerWeight q s) (integerWeight_one hq s) (integerWeight_mul hq s)
    (fun {_} hp => (hasSum_integerWeight_prime_pow hq hp hs).summable.norm) P
  have hi := (hasSum_subtype_iff_indicator (f := integerWeight q s)
    (s := Nat.factoredNumbers P)).mp hP.2
  have h1 (p : ℕ) : 1 ≤ (if q < p ∧ p.Prime then 1 + weight q p s else 1) := by
    split
    · next h => exact le_add_of_nonneg_right (weight_pos hq.one_lt h.1 hs).le
    · exact le_rfl
  calc
    _ = ∑ m ∈ T, (Nat.factoredNumbers P).indicator (integerWeight q s) m := by
      refine sum_congr rfl fun m hm => ?_
      by_cases hm0 : m = 0
      · simp [hm0, Set.indicator]
      · have hmem : m ∈ Nat.factoredNumbers P :=
          Nat.mem_factoredNumbers_of_primeFactors_subset hm0 fun p hp =>
            mem_biUnion.mpr ⟨m, hm, hp⟩
        exact (Set.indicator_of_mem hmem _).symm
    _ ≤ ∏ p ∈ P with p.Prime, ∑' j : ℕ, integerWeight q s (p ^ j) :=
      sum_le_hasSum T (fun m _ => Set.indicator_nonneg
        (fun n _ => integerWeight_nonneg q s n) m) hi
    _ = ∏ p ∈ P with p.Prime, (if q < p ∧ p.Prime then 1 + weight q p s else 1) :=
      prod_congr rfl fun p hp => (hasSum_integerWeight_prime_pow hq (mem_filter.mp hp).2 hs).tsum_eq
    _ ≤ _ := prod_le_hasProd_of_nonneg (fun p _ => zero_le_one.trans (h1 p))
      (fun p _ => h1 p) (hasProd_weight hq.one_lt hs)

theorem summable_integerWeight (hq : q.Prime) (hs : 0 < s) : Summable (integerWeight q s) :=
  summable_of_sum_le (fun m => integerWeight_nonneg q s m) (sum_integerWeight_le hq hs)

/-! ## The gated Euler transform -/

/-- Only prime divisors need to be inspected because a gate fixes exponent zero. -/
def integerGate (A : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, A p (m.factorization p)

@[simp] theorem integerGate_unit (m : ℕ) : integerGate (fun _ _ => 1) m = 1 := by
  simp [integerGate]

theorem integerGate_mem_Icc (hA : IsCharGate A) (m : ℕ) :
    integerGate A m ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : ∀ p ∈ m.primeFactors, 0 ≤ A p (m.factorization p) :=
    fun p _ => ((hA p).2 _).1
  unfold integerGate
  exact ⟨prod_nonneg hn, prod_le_one₀ hn fun p _ => ((hA p).2 _).2⟩

theorem integerGate_mul (A : ℕ → ℕ → ℝ) (hmn : m.Coprime n) :
    integerGate A (m * n) = integerGate A m * integerGate A n := by
  change (m * n).factorization.prod A = m.factorization.prod A * n.factorization.prod A
  rw [Nat.factorization_mul_of_coprime hmn, Finsupp.prod_add_index_of_disjoint]
  exact hmn.disjoint_primeFactors

theorem integerGate_prime_pow (hA : IsCharGate A) (hp : p.Prime) (j : ℕ) :
    integerGate A (p ^ j) = A p j := by
  change (p ^ j).factorization.prod A = A p j
  rw [hp.factorization_pow]
  exact Finsupp.prod_single_index (hA p).1

theorem summable_gatedIntegerWeight (hq : q.Prime) (hs : 0 < s) (hA : IsCharGate A) :
    Summable (fun m => integerGate A m * integerWeight q s m) :=
  Summable.of_nonneg_of_le
    (fun m => mul_nonneg (integerGate_mem_Icc hA m).1 (integerWeight_nonneg q s m))
    (fun m => mul_le_of_le_one_left (integerWeight_nonneg q s m) (integerGate_mem_Icc hA m).2)
    (summable_integerWeight hq hs)

def integerFourierWeight (q : ℕ) (s ξ : ℝ) (A : ℕ → ℕ → ℝ) (m : ℕ) : ℂ :=
  (↑(integerGate A m * integerWeight q s m) : ℂ) * charPhase (ξ * (s * cost q m))

theorem integerFourierWeight_of_not_rough (hm : ¬ rough q m) (s ξ : ℝ) (A : ℕ → ℕ → ℝ) :
    integerFourierWeight q s ξ A m = 0 := by
  simp [integerFourierWeight, integerWeight_of_not_rough hm]

@[simp] theorem integerFourierWeight_zero (q : ℕ) (s ξ : ℝ) (A : ℕ → ℕ → ℝ) :
    integerFourierWeight q s ξ A 0 = 0 :=
  integerFourierWeight_of_not_rough (by simp [rough]) s ξ A

private theorem integerFourierWeight_one (hq : q.Prime) (s ξ : ℝ) (A : ℕ → ℕ → ℝ) :
    integerFourierWeight q s ξ A 1 = 1 := by
  simp [integerFourierWeight, integerGate, integerWeight_one hq, cost_eq_sum_primeExponentCost hq]

private theorem integerFourierWeight_mul (hq : q.Prime) (s ξ : ℝ) (A : ℕ → ℕ → ℝ)
    {m n : ℕ} (hmn : m.Coprime n) :
    integerFourierWeight q s ξ A (m * n) =
      integerFourierWeight q s ξ A m * integerFourierWeight q s ξ A n := by
  simp only [integerFourierWeight, integerGate_mul A hmn, integerWeight_mul hq s hmn,
    cost_mul_of_coprime hq hmn, mul_add, charPhase_add, Complex.ofReal_mul]
  ring

theorem summable_norm_integerFourierWeight (hq : q.Prime) (hs : 0 < s) (hA : IsCharGate A)
    (ξ : ℝ) : Summable (fun m => ‖integerFourierWeight q s ξ A m‖) := by
  refine (summable_gatedIntegerWeight hq hs hA).congr fun m => ?_
  rw [integerFourierWeight, norm_mul, norm_charPhase, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (integerGate_mem_Icc hA m).1 (integerWeight_nonneg q s m))]

private theorem tsum_integerFourierWeight_prime_pow (hq : q.Prime) (hp : p.Prime)
    (hA : IsCharGate A) (s ξ : ℝ) :
    (∑' j : ℕ, integerFourierWeight q s ξ A (p ^ j)) =
      if q < p ∧ p.Prime then localFourierWeight q p s ξ (A p) else 1 := by
  by_cases hqp : q < p
  · rw [ite_eq_left (And.intro hqp hp), localFourierWeight]
    refine tsum_congr fun j => ?_
    rw [integerFourierWeight, integerGate_prime_pow hA hp, integerWeight_prime_pow hq hp,
      ite_eq_left hqp, cost_prime_pow hq hp, Complex.ofReal_mul]
  · rw [ite_eq_right (fun h : q < p ∧ p.Prime => hqp h.1), tsum_eq_single (0 : ℕ)]
    · rw [pow_zero, integerFourierWeight_one hq]
    · intro j hj
      simp [integerFourierWeight, integerWeight_prime_pow hq hp, hqp, hj]

/-- The prime product converges to the sum on actual integers. -/
theorem hasProd_integerFourierWeight (hq : q.Prime) (hs : 0 < s) (hA : IsCharGate A) (ξ : ℝ) :
    HasProd (fun p : ℕ => if q < p ∧ p.Prime then localFourierWeight q p s ξ (A p) else 1)
      (∑' m, integerFourierWeight q s ξ A m) := by
  have he := EulerProduct.eulerProduct_hasProd_mulIndicator
    (f := integerFourierWeight q s ξ A) (integerFourierWeight_one hq s ξ A)
    (integerFourierWeight_mul hq s ξ A) (summable_norm_integerFourierWeight hq hs hA ξ)
    (integerFourierWeight_zero q s ξ A)
  refine he.congr_fun fun p => ?_
  by_cases hp : p.Prime
  · rw [Set.mulIndicator_of_mem (show p ∈ {n : ℕ | n.Prime} from hp)]
    exact (tsum_integerFourierWeight_prime_pow hq hp hA s ξ).symm
  · rw [Set.mulIndicator_of_notMem (show p ∉ {n : ℕ | n.Prime} from hp)]
    exact ite_eq_right (fun h => hp h.2)

theorem hasSum_integerFourierWeight (hq : q.Prime) (hs : 0 < s) (hA : IsCharGate A) (ξ : ℝ) :
    HasSum (integerFourierWeight q s ξ A)
      ((Real.exp (logProduct q s) : ℂ) * charPhase (ξ * (s * meanCost q s)) *
        gatedCostChar q s ξ A) :=
  (summable_norm_integerFourierWeight hq hs hA ξ).of_norm.hasSum_iff.mpr
    ((hasProd_integerFourierWeight hq hs hA ξ).unique (hasProd_fourierWeight hq.one_lt hs hA ξ))

/-! ## Normalization and centering -/

private theorem isCharGate_unit : IsCharGate (fun _ _ => 1) :=
  fun _ => ⟨rfl, fun _ => ⟨zero_le_one, le_rfl⟩⟩

theorem hasSum_integerWeight (hq : q.Prime) (hs : 0 < s) :
    HasSum (integerWeight q s) (Real.exp (logProduct q s)) := by
  have h := hasSum_integerFourierWeight hq hs isCharGate_unit 0
  simp only [zero_mul, charPhase_zero, mul_one, gatedCostChar_one, costChar_zero hq.one_lt hs] at h
  apply Complex.hasSum_ofReal.mp
  refine h.congr_fun fun m => ?_
  simp [integerFourierWeight]

theorem tsum_integerWeight (hq : q.Prime) (hs : 0 < s) :
    (∑' m, integerWeight q s m) = Real.exp (logProduct q s) :=
  (hasSum_integerWeight hq hs).tsum_eq

/-- The partition function, with the support condition in the summation index. -/
theorem tsum_rough_exp_neg_cost (hq : q.Prime) (hs : 0 < s) :
    (∑' m : {m : ℕ // rough q m}, Real.exp (-(s * cost q m))) = Real.exp (logProduct q s) :=
  ((hasSum_subtype_iff_indicator (s := {m : ℕ | rough q m})
    (f := fun m => Real.exp (-(s * cost q m)))).mpr (hasSum_integerWeight hq hs)).tsum_eq

def integerMass (q : ℕ) (s : ℝ) (m : ℕ) : ℝ :=
  integerWeight q s m / Real.exp (logProduct q s)

theorem integerMass_of_rough (hm : rough q m) (s : ℝ) :
    integerMass q s m = Real.exp (-(s * cost q m) - logProduct q s) := by
  rw [integerMass, integerWeight_of_rough hm, Real.exp_sub]

theorem integerMass_of_not_rough (hm : ¬ rough q m) (s : ℝ) : integerMass q s m = 0 := by
  rw [integerMass, integerWeight_of_not_rough hm, zero_div]

@[simp] theorem integerMass_zero (q : ℕ) (s : ℝ) : integerMass q s 0 = 0 := by
  simp [integerMass]

theorem integerMass_nonneg (q : ℕ) (s : ℝ) (m : ℕ) : 0 ≤ integerMass q s m :=
  div_nonneg (integerWeight_nonneg q s m) (Real.exp_pos _).le

theorem hasSum_integerMass (hq : q.Prime) (hs : 0 < s) : HasSum (integerMass q s) 1 := by
  have h := (hasSum_integerWeight hq hs).div_const (Real.exp (logProduct q s))
  rw [div_self (Real.exp_pos _).ne'] at h
  exact h

theorem summable_gatedIntegerMass (hq : q.Prime) (hs : 0 < s) (hA : IsCharGate A) :
    Summable (fun m => integerGate A m * integerMass q s m) := by
  simpa only [integerMass, mul_div_assoc] using
    (summable_gatedIntegerWeight hq hs hA).div_const (Real.exp (logProduct q s))

def centeredIntegerCost (q : ℕ) (s : ℝ) (m : ℕ) : ℝ :=
  s * (cost q m - meanCost q s)

/-- The gate weights the original law; it does not change the normalizing constant. -/
theorem hasSum_gatedIntegerChar (hq : q.Prime) (hs : 0 < s) (hA : IsCharGate A) (ξ : ℝ) :
    HasSum (fun m => (↑(integerGate A m * integerMass q s m) : ℂ) *
      charPhase (ξ * centeredIntegerCost q s m)) (gatedCostChar q s ξ A) := by
  have hc : (Real.exp (logProduct q s) : ℂ) * charPhase (ξ * (s * meanCost q s)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (Complex.exp_ne_zero _)
  have h := (hasSum_integerFourierWeight hq hs hA ξ).div_const
    ((Real.exp (logProduct q s) : ℂ) * charPhase (ξ * (s * meanCost q s)))
  rw [mul_div_cancel_left₀ _ hc] at h
  refine h.congr_fun fun m => ?_
  have he : ξ * (s * cost q m) =
      ξ * centeredIntegerCost q s m + ξ * (s * meanCost q s) := by
    unfold centeredIntegerCost
    ring
  rw [eq_div_iff hc, integerFourierWeight, he, charPhase_add, mul_mul_mul_comm,
    ← Complex.ofReal_mul, mul_assoc (integerGate A m), integerMass,
    div_mul_cancel₀ _ (Real.exp_pos _).ne']

theorem gatedCostChar_eq_tsum (hq : q.Prime) (hs : 0 < s) (hA : IsCharGate A) (ξ : ℝ) :
    gatedCostChar q s ξ A = ∑' m, (↑(integerGate A m * integerMass q s m) : ℂ) *
      charPhase (ξ * centeredIntegerCost q s m) :=
  (hasSum_gatedIntegerChar hq hs hA ξ).tsum_eq.symm

theorem costChar_eq_tsum (hq : q.Prime) (hs : 0 < s) (ξ : ℝ) :
    costChar q s ξ = ∑' m, (integerMass q s m : ℂ) * charPhase (ξ * centeredIntegerCost q s m) := by
  simpa only [gatedCostChar_one, integerGate_unit, one_mul] using
    gatedCostChar_eq_tsum hq hs isCharGate_unit ξ

theorem spectralMean_gatedCostChar_eq_tsum (hq : q.Prime) (hs : 0 < s) (hA : IsCharGate A)
    (g : 𝓢(ℝ, ℂ)) :
    spectralMean (fun ξ => gatedCostChar q s ξ A) g =
      ∑' m, (↑(integerGate A m * integerMass q s m) : ℂ) * g (centeredIntegerCost q s m) := by
  simp_rw [gatedCostChar_eq_tsum hq hs hA]
  exact spectralMean_eq_tsum (summable_gatedIntegerMass hq hs hA) (centeredIntegerCost q s) g

theorem spectralMean_costChar_eq_tsum (hq : q.Prime) (hs : 0 < s) (g : 𝓢(ℝ, ℂ)) :
    spectralMean (costChar q s) g =
      ∑' m, (integerMass q s m : ℂ) * g (centeredIntegerCost q s m) := by
  simpa only [gatedCostChar_one, integerGate_unit, one_mul] using
    spectralMean_gatedCostChar_eq_tsum hq hs isCharGate_unit g

#print axioms summable_integerWeight
#print axioms hasProd_integerFourierWeight
#print axioms hasSum_integerFourierWeight
#print axioms hasSum_integerWeight
#print axioms tsum_rough_exp_neg_cost
#print axioms hasSum_integerMass
#print axioms hasSum_gatedIntegerChar
#print axioms gatedCostChar_eq_tsum
#print axioms costChar_eq_tsum
#print axioms spectralMean_gatedCostChar_eq_tsum
#print axioms spectralMean_costChar_eq_tsum

end

end Sidep.PrimeBalance
