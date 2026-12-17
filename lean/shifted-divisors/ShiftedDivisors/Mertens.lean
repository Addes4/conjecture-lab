module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite prime weights for the dense-prefix count

The interval `(b, n]` excludes the small primes through `b`. In the two applications
`b = 1` or `b = 7`. To allow repeated prime factors, a child formed by appending `p`
uses the weights at `p - 1`, not at `p`. The two telescoping identities account for
the mass and the logarithmic moment of all children in one interval of primes.
-/

@[expose] public section

namespace Sidep.ShiftedDivisors.Mertens

open Finset Real

noncomputable def A (b n : ℕ) : ℝ :=
  ∑ p ∈ Ioc b n with p.Prime, log p / ((p : ℝ) - 1)

noncomputable def V (b n : ℕ) : ℝ :=
  ∏ p ∈ Ioc b n with p.Prime, (1 - 1 / (p : ℝ))

variable {b i j n p : ℕ}

theorem A_of_le (h : n ≤ b) : A b n = 0 := by
  simp [A, Ioc_eq_empty_of_le h]

theorem V_of_le (h : n ≤ b) : V b n = 1 := by
  simp [V, Ioc_eq_empty_of_le h]

@[simp] theorem A_self (b : ℕ) : A b b = 0 := A_of_le le_rfl

@[simp] theorem V_self (b : ℕ) : V b b = 1 := V_of_le le_rfl

theorem A_one_pred (p : ℕ) :
    A 1 (p - 1) = ∑ q ∈ p.primesBelow, log q / ((q : ℝ) - 1) := by
  rw [A, Nat.primesBelow_eq_primesLE_sub_one, Nat.primesLE_eq_filter_Ioc_one]

theorem V_one_pred (p : ℕ) :
    V 1 (p - 1) = ∏ q ∈ p.primesBelow, (1 - 1 / (q : ℝ)) := by
  rw [V, Nat.primesBelow_eq_primesLE_sub_one, Nat.primesLE_eq_filter_Ioc_one]

theorem A_add (hbi : b ≤ i) (hij : i ≤ j) : A b i + A i j = A b j := by
  unfold A
  simp only [sum_filter]
  exact sum_Ioc_consecutive _ hbi hij

theorem V_mul (hbi : b ≤ i) (hij : i ≤ j) : V b i * V i j = V b j := by
  unfold V
  simp only [prod_filter]
  exact prod_Ioc_consecutive _ hbi hij

theorem A_nonneg (b n : ℕ) : 0 ≤ A b n := by
  refine sum_nonneg fun p member => div_nonneg (log_natCast_nonneg p) ?_
  exact sub_nonneg.mpr (by exact_mod_cast (mem_filter.mp member).2.one_le)

private theorem factor_pos (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have big : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (p : ℝ))).mpr big)

theorem V_pos (b n : ℕ) : 0 < V b n :=
  prod_pos fun _ member => factor_pos (mem_filter.mp member).2

theorem V_le_one (b n : ℕ) : V b n ≤ 1 :=
  prod_le_one₀ (fun _ member => (factor_pos (mem_filter.mp member).2).le)
    fun _ _ => sub_le_self _ (by positivity)

theorem A_mono (b : ℕ) : Monotone (A b) := by
  intro i j hij
  rcases le_total b i with hbi | hib
  · rw [← A_add hbi hij]
    exact le_add_of_nonneg_right (A_nonneg _ _)
  · rw [A_of_le hib]
    exact A_nonneg _ _

theorem V_antitone (b : ℕ) : Antitone (V b) := by
  intro i j hij
  rcases le_total b i with hbi | hib
  · rw [← V_mul hbi hij]
    exact mul_le_of_le_one_right (V_pos _ _).le (V_le_one _ _)
  · rw [V_of_le hib]
    exact V_le_one _ _

theorem A_succ (h : b ≤ n) :
    A b (n + 1) = A b n +
      if (n + 1).Prime then log (↑(n + 1 : ℕ)) / (↑(n + 1 : ℕ) - (1 : ℝ)) else 0 := by
  unfold A
  rw [sum_filter, sum_filter, sum_Ioc_succ_top h]

theorem V_succ (h : b ≤ n) :
    V b (n + 1) = V b n *
      if (n + 1).Prime then 1 - 1 / (↑(n + 1 : ℕ) : ℝ) else 1 := by
  unfold V
  rw [prod_filter, prod_filter, prod_Ioc_succ_top h]

theorem A_prime (hbp : b < p) (hp : p.Prime) :
    A b p = A b (p - 1) + log p / ((p : ℝ) - 1) := by
  cases p with
  | zero => omega
  | succ n => simpa only [ite_eq_left hp, Nat.succ_sub_one] using A_succ (Nat.le_of_lt_succ hbp)

theorem V_prime (hbp : b < p) (hp : p.Prime) :
    V b p = V b (p - 1) * (1 - 1 / (p : ℝ)) := by
  cases p with
  | zero => omega
  | succ n => simpa only [ite_eq_left hp, Nat.succ_sub_one] using V_succ (Nat.le_of_lt_succ hbp)

theorem V_step (hbp : b < p) (hp : p.Prime) :
    V b (p - 1) = V b p + V b (p - 1) / p := by
  rw [V_prime hbp hp]
  ring

theorem VA_step (hbp : b < p) (hp : p.Prime) (c : ℝ) :
    V b (p - 1) * (c - A b (p - 1)) = V b p * (c - A b p) +
      V b (p - 1) / p * (c + log p - A b (p - 1)) := by
  rw [V_prime hbp hp, A_prime hbp hp]
  have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp₁ : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  field_simp
  ring

private theorem telescope (hij : i ≤ j) (f g : ℕ → ℝ)
    (step : ∀ n ≥ i, f n = f (n + 1) + if (n + 1).Prime then g (n + 1) else 0) :
    f i = f j + ∑ p ∈ Ioc i j with p.Prime, g p := by
  rw [sum_filter]
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [sum_Ioc_succ_top hj, ih, step j hj]
    ring

/-- The mass at `i` splits into the terminal mass at `j` and one child per prime. -/
theorem V_telescope (hbi : b ≤ i) (hij : i ≤ j) :
    V b i = V b j + ∑ p ∈ Ioc i j with p.Prime, V b (p - 1) / p := by
  refine telescope hij (V b) _ ?_
  intro n hn
  by_cases hp : (n + 1).Prime
  · simpa only [ite_eq_left hp, Nat.succ_sub_one] using
      V_step (Nat.lt_succ_of_le (hbi.trans hn)) hp
  · simp [V_succ (hbi.trans hn), hp]

/-- Take `c = log (t * a)` at a node `a`. Appending `p` adds `log p` to `c`. -/
theorem VA_telescope (hbi : b ≤ i) (hij : i ≤ j) (c : ℝ) :
    V b i * (c - A b i) = V b j * (c - A b j) +
      ∑ p ∈ Ioc i j with p.Prime, V b (p - 1) / p * (c + log p - A b (p - 1)) := by
  refine telescope hij (fun n => V b n * (c - A b n)) _ ?_
  intro n hn
  by_cases hp : (n + 1).Prime
  · simpa only [ite_eq_left hp, Nat.succ_sub_one] using
      VA_step (Nat.lt_succ_of_le (hbi.trans hn)) hp c
  · simp [V_succ (hbi.trans hn), A_succ (hbi.trans hn), hp]

/-! ## Bounding the prime sum by Legendre's formula and Chebyshev's inequalities -/

private theorem log_increment (n : ℕ) :
    (n : ℝ) * (log ((n : ℝ) + 1) - log n) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have positive : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← log_div (by positivity) positive.ne']
  calc
    _ ≤ (n : ℝ) * (((n : ℝ) + 1) / n - 1) :=
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) positive.le
    _ = 1 := by field_simp; ring

/-- The elementary factorial estimate also bounds `∑ log (n / i)` in rough counts. -/
theorem log_factorial_bounds (n : ℕ) :
    (n : ℝ) * log n - n ≤ log n.factorial ∧ log n.factorial ≤ (n : ℝ) * log n := by
  constructor
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity)
        (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
      push_cast
      linarith only [ih, log_increment n]
  · have upper := log_le_log (Nat.cast_pos.mpr n.factorial_pos)
      (Nat.cast_le.mpr n.factorial_le_pow)
    rwa [Nat.cast_pow, log_pow] at upper

private theorem log_factorial_eq (n : ℕ) :
    log n.factorial = ∑ p ∈ n.primesLE, (n.factorial.factorization p : ℝ) * log p := by
  have support : n.factorial.primeFactors = n.primesLE := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    constructor
    · exact fun h => ⟨h.1.dvd_factorial.mp h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1, n.factorial_ne_zero⟩
  rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, support]

/-- The error in replacing the exponent of `p` in `n!` by `n/(p-1)` is bounded
by the number of digits, since each digit is at most `p-1`. -/
private theorem exponent_bounds (hn : 0 < n) (hp : p.Prime) :
    (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) ∧
    (n : ℝ) / ((p : ℝ) - 1) ≤ n.factorial.factorization p + ((p.log n : ℝ) + 1) := by
  have digits := List.sum_le_length_nsmul (p.digits n) (p - 1)
    (fun _ hd => Nat.le_sub_one_of_lt (Nat.digits_lt_base hp.one_lt hd))
  rw [Nat.length_digits p n hp.one_lt hn.ne', smul_eq_mul] at digits
  have legendre := Nat.sub_one_mul_factorization_factorial (n := n) hp
  have lower : (p - 1) * n.factorial.factorization p ≤ n :=
    legendre.le.trans (Nat.sub_le _ _)
  have upper : n ≤ (p - 1) * (n.factorial.factorization p + (p.log n + 1)) := by
    rw [Nat.mul_add, legendre, Nat.mul_comm (p - 1) (p.log n + 1)]
    omega
  have positive : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have cast : (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  constructor
  · rw [le_div_iff₀ positive, mul_comm, cast]
    exact_mod_cast lower
  · rw [div_le_iff₀ positive, mul_comm, cast]
    exact_mod_cast upper

/-- Summing the digit-length errors contributes exactly the majorant `ψ + θ`. -/
theorem factorial_comparison (hn : 0 < n) :
    log n.factorial ≤ (n : ℝ) * A 0 n ∧
    (n : ℝ) * A 0 n ≤ log n.factorial + (Chebyshev.psi n + Chebyshev.theta n) := by
  rw [log_factorial_eq, A, ← Nat.primesLE_eq_filter_Ioc_zero, mul_sum,
    Chebyshev.psi_eq_sum_mul_log_prime, Chebyshev.theta_eq_sum_primesLE_log,
    ← sum_add_distrib, ← sum_add_distrib]
  constructor
  · refine sum_le_sum fun p member => ?_
    have lower := (exponent_bounds hn (Nat.prime_of_mem_primesLE member)).1
    exact (mul_le_mul_of_nonneg_right lower (log_natCast_nonneg p)).trans_eq (by ring)
  · refine sum_le_sum fun p member => ?_
    have upper := (exponent_bounds hn (Nat.prime_of_mem_primesLE member)).2
    calc
      _ = (n : ℝ) / ((p : ℝ) - 1) * log p := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right upper (log_natCast_nonneg p)).trans_eq (by ring)

theorem A_full_bounds (hn : 0 < n) :
    log n - 1 ≤ A 0 n ∧ A 0 n ≤ log n + 10 := by
  have positive : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨below, above⟩ := log_factorial_bounds n
  obtain ⟨lower, upper⟩ := factorial_comparison hn
  constructor
  · refine le_of_mul_le_mul_left ?_ positive
    linarith only [lower, below]
  · refine le_of_mul_le_mul_left ?_ positive
    have log4 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith only [upper, above, Chebyshev.psi_le_const_mul_self positive.le,
      Chebyshev.theta_le_log4_mul_x positive.le, mul_le_mul_of_nonneg_right log4 positive.le]

private theorem cutoff_cost (b : ℕ) : A 0 b ≤ b := by
  rw [A, sum_filter]
  calc
    _ ≤ ∑ _p ∈ Ioc 0 b, (1 : ℝ) := by
      refine sum_le_sum fun p _ => ?_
      by_cases hp : p.Prime
      · rw [ite_eq_left hp]
        exact (div_le_one (sub_pos.mpr (by exact_mod_cast hp.one_lt))).mpr
          (log_le_sub_one_of_pos (Nat.cast_pos.mpr hp.pos))
      · simp [hp]
    _ = _ := by simp

/-- A common pair of constants for the unrestricted and the `7`-rough trees. -/
theorem A_bounds (hb : b ≤ 7) (hn : 0 < n) :
    log n - 8 ≤ A b n ∧ A b n ≤ log n + 10 := by
  obtain ⟨lower, upper⟩ := A_full_bounds hn
  have small : A 0 b ≤ 7 := (cutoff_cost b).trans (by exact_mod_cast hb)
  rcases le_total b n with h | h
  · have split := A_add (Nat.zero_le b) h
    constructor <;> linarith only [lower, upper, small, split, A_nonneg 0 b]
  · rw [A_of_le h]
    constructor <;> linarith only [lower, small, A_mono 0 h, log_natCast_nonneg n]

private theorem A_near_log (hb : b ≤ 7) (hn : 0 < n) {x : ℝ}
    (lower : (n : ℝ) ≤ x) (upper : x ≤ 2 * n) : |A b n - log x| ≤ 10 := by
  have positive : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have left := log_le_log positive lower
  have right := log_le_log (positive.trans_le lower) upper
  rw [log_mul (by norm_num) positive.ne'] at right
  obtain ⟨below, above⟩ := A_bounds hb hn
  rw [abs_le]
  constructor <;> linarith only [left, right, below, above,
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem A_sub_log_bound (hb : b ≤ 7) (hn : 0 < n) : |A b n - log n| ≤ 10 :=
  A_near_log hb hn le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem A_pred_sub_log_bound (hb : b ≤ 7) (hp : p.Prime) :
    |A b (p - 1) - log p| ≤ 10 := by
  have := hp.two_le
  exact A_near_log hb (by omega) (by exact_mod_cast Nat.sub_le p 1)
    (by exact_mod_cast (show p ≤ 2 * (p - 1) by omega))

theorem A_floor_sub_log_bound (hb : b ≤ 7) {x : ℝ} (hx : 1 ≤ x) :
    |A b ⌊x⌋₊ - log x| ≤ 10 := by
  have positive := Nat.floor_pos.mpr hx
  have lower : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast positive
  exact A_near_log hb positive (Nat.floor_le (by linarith)) (by linarith [Nat.lt_floor_add_one x])

/-! ## Two-sided bounds for the finite Euler product

At a prime the change in `V * (A + c)` has the sign of `log p - A(p - 1) - c`.
Thus `c = 10` and `c = -10` give opposite inequalities, with no series estimates.
-/

theorem VA_increment (hbp : b < p) (hp : p.Prime) (c : ℝ) :
    V b p * (A b p + c) - V b (p - 1) * (A b (p - 1) + c) =
      V b (p - 1) / p * (log p - A b (p - 1) - c) := by
  linarith only [VA_step hbp hp (-c)]

theorem V_mul_A_add_le (hb : b ≤ 7) (n : ℕ) : V b n * (A b n + 10) ≤ 10 := by
  rcases le_total b n with h | h
  · have balance := VA_telescope (b := b) le_rfl h (-10)
    rw [V_self, A_self, sub_zero, one_mul] at balance
    have terms : (∑ p ∈ Ioc b n with p.Prime,
        V b (p - 1) / p * (-10 + log p - A b (p - 1))) ≤ 0 := by
      refine sum_nonpos fun p member => mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (V_pos _ _).le (Nat.cast_nonneg _)) ?_
      linarith only [(abs_le.mp (A_pred_sub_log_bound hb (mem_filter.mp member).2)).1]
    linarith only [balance, terms]
  · rw [V_of_le h, A_of_le h]
    norm_num

theorem V_mul_A_sub_mono (hb : b ≤ 7) (hbi : b ≤ i) (hij : i ≤ j) :
    V b i * (A b i - 10) ≤ V b j * (A b j - 10) := by
  have terms : 0 ≤ ∑ p ∈ Ioc i j with p.Prime,
      V b (p - 1) / p * (10 + log p - A b (p - 1)) := by
    refine sum_nonneg fun p member => mul_nonneg
      (div_nonneg (V_pos _ _).le (Nat.cast_nonneg _)) ?_
    linarith only [(abs_le.mp (A_pred_sub_log_bound hb (mem_filter.mp member).2)).2]
  linarith only [VA_telescope hbi hij 10, terms]

/-- Crude initial value: including all integers `2, ..., n` would give exactly `1/n`. -/
theorem one_div_le_V (b : ℕ) (hn : 0 < n) : 1 / (n : ℝ) ≤ V b n := by
  change 1 ≤ n at hn
  induction n, hn using Nat.le_induction with
  | base =>
    have first : V b 1 = 1 := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · rw [V, ← Nat.primesLE_eq_filter_Ioc_zero, Nat.primesLE_one, prod_empty]
      · exact V_of_le hb
    simp [first]
  | succ n hn ih =>
    have positive : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rcases le_or_gt (n + 1) b with small | large
    · rw [V_of_le small]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_pos n)
    rw [V_succ (Nat.le_of_lt_succ large)]
    by_cases hp : (n + 1).Prime
    · rw [ite_eq_left hp]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (factor_pos hp).le)
      rw [Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by field_simp; ring)
    · rw [ite_eq_right hp, mul_one]
      exact (one_div_le_one_div_of_le positive (Nat.cast_le.mpr (Nat.le_succ n))).trans ih

private theorem half_le_log_two : 1 / 2 ≤ log 2 := by
  have bound := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at bound
  exact bound

/-- Starting the increasing product at `2^40` makes `A - 10` positive uniformly
in `b`. Below that point the crude initial estimate suffices. -/
theorem V_log_lower (hb : b ≤ 7) {x : ℝ} (hx : 2 ≤ x) (lower : (n : ℝ) ≤ x) :
    (1 : ℝ) / 2 ^ 41 ≤ V b n * log x := by
  let start : ℕ := 2 ^ 40
  have start_pos : 0 < start := by unfold start; positivity
  have start_big : b ≤ start := hb.trans (by unfold start; norm_num)
  have cast : (start : ℝ) = (2 : ℝ) ^ 40 := by unfold start; norm_num
  have start_log : 20 ≤ log start := by
    rw [cast, log_pow]
    norm_num
    linarith only [half_le_log_two]
  have first : (1 : ℝ) / 2 ^ 41 ≤ V b start * (1 / 2) := by
    have crude := one_div_le_V b start_pos
    rw [cast] at crude
    calc
      _ = (1 : ℝ) / 2 ^ 40 * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right crude (by norm_num)
  rcases le_total n start with h | h
  · have log_lower := half_le_log_two.trans (log_le_log (by norm_num) hx)
    exact first.trans (mul_le_mul (V_antitone b h) log_lower (by norm_num) (V_pos _ _).le)
  · have positive := start_pos.trans_le h
    have initial : 1 / 2 ≤ A b start - 10 := by
      rw [le_sub_iff_add_le]
      refine le_trans ?_ (A_bounds hb start_pos).1
      rw [le_sub_iff_add_le]
      exact le_trans (by norm_num) start_log
    have final : A b n - 10 ≤ log x := by
      linarith only [(A_bounds hb positive).2, log_le_log (Nat.cast_pos.mpr positive) lower]
    calc
      _ ≤ V b start * (1 / 2) := first
      _ ≤ V b start * (A b start - 10) := mul_le_mul_of_nonneg_left initial (V_pos _ _).le
      _ ≤ V b n * (A b n - 10) := V_mul_A_sub_mono hb start_big h
      _ ≤ _ := mul_le_mul_of_nonneg_left final (V_pos _ _).le

theorem V_log_upper (hb : b ≤ 7) {x : ℝ} (hx : 0 < x) (upper : x ≤ 4 * n) :
    V b n * log x ≤ 10 := by
  have positive : 0 < (n : ℝ) := by linarith
  have log_bound := log_le_log hx upper
  rw [log_mul (by norm_num) positive.ne'] at log_bound
  have log_four : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (V_pos _ _).le) (V_mul_A_add_le hb n)
  linarith only [log_bound, log_four, (A_bounds hb (Nat.cast_pos.mp positive)).1]

/-- The same constants work with `x = 2n`, with `n = p - 1, x = p`,
and with `n = ⌊y⌋, x = 2y`. -/
theorem V_near_bounds (hb : b ≤ 7) {x : ℝ} (hx : 2 ≤ x)
    (lower : (n : ℝ) ≤ x) (upper : x ≤ 4 * n) :
    1 / 2 ^ 41 / log x ≤ V b n ∧ V b n ≤ 10 / log x := by
  have positive := log_pos (by linarith : 1 < x)
  exact ⟨(div_le_iff₀ positive).mpr (V_log_lower hb hx lower),
    (le_div_iff₀ positive).mpr (V_log_upper hb (by linarith) upper)⟩

theorem V_bounds (hb : b ≤ 7) (hn : 0 < n) :
    1 / 2 ^ 41 / log (2 * n) ≤ V b n ∧ V b n ≤ 10 / log (2 * n) := by
  have one : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  exact V_near_bounds hb (by linarith) (by linarith) (by linarith)

theorem V_pred_bounds (hb : b ≤ 7) (hp : 2 ≤ p) :
    1 / 2 ^ 41 / log p ≤ V b (p - 1) ∧ V b (p - 1) ≤ 10 / log p :=
  V_near_bounds hb (by exact_mod_cast hp) (by exact_mod_cast Nat.sub_le p 1)
    (by exact_mod_cast (show p ≤ 4 * (p - 1) by omega))

theorem V_floor_bounds (hb : b ≤ 7) {x : ℝ} (hx : 1 ≤ x) :
    1 / 2 ^ 41 / log (2 * x) ≤ V b ⌊x⌋₊ ∧ V b ⌊x⌋₊ ≤ 10 / log (2 * x) := by
  have lower : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hx
  exact V_near_bounds hb (by linarith) (by linarith [Nat.floor_le (by linarith : 0 ≤ x)])
    (by linarith [Nat.lt_floor_add_one x])

/-! ## Local identities for stopping at a product threshold

The state `(a, i)` records the current product and the last excluded integer.
The root is `(1, b)`. At each node the terminal state is `(a, ⌊t*a⌋)` and
the state of the child for prime `p` is `(a*p, p-1)`.
-/

noncomputable def children (t : ℝ) (a i : ℕ) : Finset ℕ :=
  (Ioc i ⌊t * a⌋₊).filter Nat.Prime

noncomputable def mass (b a i : ℕ) : ℝ := V b i / a

noncomputable def potential (b : ℕ) (t : ℝ) (a i : ℕ) : ℝ := log (t * a) - A b i

noncomputable def moment (b : ℕ) (t : ℝ) (a i : ℕ) : ℝ :=
  mass b a i * potential b t a i

variable {a : ℕ} {t Y : ℝ}

theorem mem_children :
    p ∈ children t a i ↔ i < p ∧ (p : ℝ) ≤ t * a ∧ p.Prime := by
  rw [children, mem_filter, mem_Ioc]
  exact ⟨fun h => ⟨h.1.1, (Nat.le_floor_iff' h.2.ne_zero).mp h.1.2, h.2⟩,
    fun h => ⟨⟨h.1, Nat.le_floor h.2.1⟩, h.2.2⟩⟩

theorem mass_pos (b i : ℕ) (ha : 0 < a) : 0 < mass b a i :=
  div_pos (V_pos _ _) (Nat.cast_pos.mpr ha)

@[simp] theorem mass_root (b : ℕ) : mass b 1 b = 1 := by simp [mass]

@[simp] theorem potential_root (b : ℕ) (t : ℝ) : potential b t 1 b = log t := by
  simp [potential]

@[simp] theorem moment_root (b : ℕ) (t : ℝ) : moment b t 1 b = log t := by
  simp [moment]

theorem mass_split (hbi : b ≤ i) (fits : (i : ℝ) ≤ t * a) :
    mass b a i = mass b a ⌊t * a⌋₊ +
      ∑ p ∈ children t a i, mass b (a * p) (p - 1) := by
  unfold mass children
  rw [V_telescope hbi (Nat.le_floor fits), add_div, sum_div]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl ?_)
  intro p _
  rw [Nat.cast_mul]
  ring

theorem moment_split (hbi : b ≤ i) (ht : 0 < t) (ha : 0 < a) (fits : (i : ℝ) ≤ t * a) :
    moment b t a i = moment b t a ⌊t * a⌋₊ +
      ∑ p ∈ children t a i, moment b t (a * p) (p - 1) := by
  unfold moment mass potential children
  rw [div_mul_eq_mul_div, VA_telescope hbi (Nat.le_floor fits), add_div, sum_div]
  refine congrArg₂ (· + ·) (by ring) (sum_congr rfl ?_)
  intro p member
  have prime := (mem_filter.mp member).2
  rw [Nat.cast_mul, ← mul_assoc t, log_mul (by positivity) (Nat.cast_ne_zero.mpr prime.ne_zero)]
  ring

theorem terminal_potential_bound (hb : b ≤ 7) (fits : 1 ≤ t * a) :
    |potential b t a ⌊t * a⌋₊| ≤ 10 := by
  rw [potential, abs_sub_comm]
  exact A_floor_sub_log_bound hb fits

/-- The first crossing has `a < Y ≤ a*p` and `p ≤ t*a`, so `t*Y ≤ (t*a)^2`.
Both sides of the potential bound are needed for the lower density estimate. -/
theorem crossing_potential_bounds (hb : b ≤ 7) (ht : 0 < t) (ha : 0 < a)
    (hp : p.Prime) (fits : (p : ℝ) ≤ t * a) (small : (a : ℝ) < Y)
    (hit : Y ≤ ((a * p : ℕ) : ℝ)) :
    log (t * Y) / 2 - 10 ≤ potential b t (a * p) (p - 1) ∧
    potential b t (a * p) (p - 1) ≤ log (t * Y) + 10 := by
  have positive : 0 < t * a := mul_pos ht (Nat.cast_pos.mpr ha)
  have target : 0 < Y := (Nat.cast_pos.mpr ha).trans small
  have square : t * Y ≤ (t * a) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hit ht.le).trans ?_
    rw [Nat.cast_mul, ← mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left fits positive.le
  have lower := log_le_log (mul_pos ht target) square
  rw [log_pow, Nat.cast_ofNat] at lower
  have upper := log_le_log positive (mul_le_mul_of_nonneg_left small.le ht.le)
  obtain ⟨left, right⟩ := abs_le.mp (A_pred_sub_log_bound hb hp)
  rw [potential, Nat.cast_mul, ← mul_assoc t, log_mul positive.ne' (Nat.cast_ne_zero.mpr hp.ne_zero)]
  constructor <;> linarith only [lower, upper, left, right]

#print axioms V_telescope
#print axioms VA_telescope
#print axioms factorial_comparison
#print axioms A_bounds
#print axioms A_pred_sub_log_bound
#print axioms A_floor_sub_log_bound
#print axioms VA_increment
#print axioms V_bounds
#print axioms V_pred_bounds
#print axioms V_floor_bounds
#print axioms mass_split
#print axioms moment_split
#print axioms terminal_potential_bound
#print axioms crossing_potential_bounds

end Sidep.ShiftedDivisors.Mertens
