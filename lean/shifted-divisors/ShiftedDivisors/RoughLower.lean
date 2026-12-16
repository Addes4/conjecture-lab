module

public import ShiftedDivisors.Dense
public import ShiftedDivisors.Mertens
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rough complementary factors in Section 5

We count positive integers no larger than a real bound `R`. Roughness excludes
all primes up to and including the specified cutoff. The sigma gap on a pair is
an integer inequality, so strictness is preserved when discarding bad factors.
-/

@[expose] public section

namespace Sidep.ShiftedDivisors

open Finset Real Filter
open scoped Classical

local notation "σ[" n "]" => ((∑ d ∈ Nat.divisors (n : ℕ), d) : ℕ)

variable {x y R : ℝ} {a d K m n p r : ℕ}

/-! ## Sieving the sum of reciprocals

Removing the multiples of a new prime `p` costs at most `1/p` of the old sum:
division by `p` injects the removed terms into the old set. In this weighted
count there is no floor error at each prime.
-/

theorem roughUpTo_floor (x y : ℝ) : roughUpTo x (⌊y⌋₊ : ℝ) = roughUpTo x y := by
  ext r
  rw [mem_roughUpTo, mem_roughUpTo]
  constructor
  · rintro ⟨fits, rough⟩
    exact ⟨fits, rough.pos, fun hp divides =>
      (Nat.floor_lt' hp.ne_zero).mp (Nat.cast_lt.mp (rough.gt hp divides))⟩
  · rintro ⟨fits, rough⟩
    exact ⟨fits, rough.pos, fun hp divides =>
      Nat.cast_lt.mpr ((Nat.floor_lt' hp.ne_zero).mpr (rough.gt hp divides))⟩

private theorem roughUpTo_one (x : ℝ) : roughUpTo x 1 = Ioc 0 ⌊x⌋₊ := by
  ext m
  rw [roughUpTo, mem_filter]
  exact ⟨And.left, fun h => ⟨h, (mem_Ioc.mp h).1,
    fun hp _ => by exact_mod_cast hp.one_lt⟩⟩

private theorem roughUpTo_succ (x : ℝ) (n : ℕ) :
    roughUpTo x ((n + 1 : ℕ) : ℝ) =
      (roughUpTo x n).filter (fun m => ¬((n + 1).Prime ∧ n + 1 ∣ m)) := by
  ext m
  rw [mem_roughUpTo, mem_filter, mem_roughUpTo]
  constructor
  · rintro ⟨le, rough⟩
    exact ⟨⟨le, rough.mono (Nat.cast_le.mpr (Nat.le_succ n))⟩,
      fun h => (rough.gt h.1 h.2).false⟩
  · rintro ⟨⟨le, rough⟩, absent⟩
    refine ⟨le, rough.pos, ?_⟩
    intro p hp divides
    have lt : n < p := Nat.cast_lt.mp (rough.gt hp divides)
    have ne : p ≠ n + 1 := fun eq => absent (eq ▸ And.intro hp divides)
    exact Nat.cast_lt.mpr (by omega)

private theorem reciprocal_multiples (x y : ℝ) (p : ℕ) :
    (∑ m ∈ roughUpTo x y with p ∣ m, 1 / (m : ℝ)) ≤
      1 / (p : ℝ) * ∑ m ∈ roughUpTo x y, 1 / (m : ℝ) := by
  rw [mul_sum]
  refine sum_le_sum_of_injOn (fun m => m / p) ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro a ha b hb same
    exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
      ((congrArg (· * p) same).trans (Nat.div_mul_cancel (mem_filter.mp hb).2))
  · intro k member
    obtain ⟨m, entry, rfl⟩ := mem_image.mp member
    obtain ⟨hm, divides⟩ := mem_filter.mp entry
    obtain ⟨bound, rough⟩ := mem_roughUpTo.mp hm
    exact mem_roughUpTo.mpr ⟨(Nat.cast_le.mpr (Nat.div_le_self m p)).trans bound,
      rough.of_dvd (Nat.div_dvd_of_dvd divides)⟩
  · intro m hm
    rw [one_div, one_div, one_div, ← mul_inv, ← Nat.cast_mul,
      Nat.mul_div_cancel' (mem_filter.mp hm).2]

private theorem reciprocal_step (x : ℝ) (n : ℕ) :
    (∑ m ∈ roughUpTo x n, 1 / (m : ℝ)) *
        (if (n + 1).Prime then 1 - 1 / ((n + 1 : ℕ) : ℝ) else 1) ≤
      ∑ m ∈ roughUpTo x ((n + 1 : ℕ) : ℝ), 1 / (m : ℝ) := by
  rw [roughUpTo_succ]
  by_cases prime : (n + 1).Prime
  · simp only [prime, true_and, ite_true]
    have split := sum_filter_add_sum_filter_not (roughUpTo x n) (fun m => n + 1 ∣ m)
      (fun m => 1 / (m : ℝ))
    linarith only [split, reciprocal_multiples x n (n + 1)]
  · simp [prime]

theorem roughUpTo_reciprocal_mul_V (x : ℝ) (hy : 1 ≤ y) :
    (∑ m ∈ Ioc 0 ⌊x⌋₊, 1 / (m : ℝ)) * Mertens.V 1 ⌊y⌋₊ ≤
      ∑ m ∈ roughUpTo x y, 1 / (m : ℝ) := by
  rw [← roughUpTo_floor x y]
  have bound : 1 ≤ ⌊y⌋₊ := Nat.floor_pos.mpr hy
  generalize ⌊y⌋₊ = n at bound ⊢
  induction n, bound using Nat.le_induction with
  | base => simp [roughUpTo_one]
  | succ n hn ih =>
    rw [Mertens.V_succ hn, ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ih ?_) (reciprocal_step x n)
    split_ifs with hp
    · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (Nat.one_le_cast.mpr hp.one_le))
    · exact zero_le_one

private theorem harmonic_lower (n : ℕ) :
    log ((n : ℝ) + 1) ≤ ∑ m ∈ Ioc 0 n, 1 / (m : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), Nat.cast_succ]
    have increment : log ((n : ℝ) + 1 + 1) - log ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      field_simp
      linarith
    linarith

theorem roughUpTo_reciprocal_lower (hx : 1 ≤ x) (hy : 1 ≤ y) :
    log x * (1 / 2 ^ 41 / log (2 * y)) ≤ ∑ m ∈ roughUpTo x y, 1 / (m : ℝ) := by
  have le := (Real.log_le_log (by linarith : 0 < x) (Nat.lt_floor_add_one x).le).trans
    (harmonic_lower ⌊x⌋₊)
  have v := (Mertens.V_floor_bounds (by decide : 1 ≤ 7) hy).1
  have logpos := Real.log_pos (by linarith : 1 < 2 * y)
  exact (mul_le_mul le v (by positivity) (sum_nonneg fun _ _ => by positivity)).trans
    (roughUpTo_reciprocal_mul_V x hy)

/-! ## Appending one large prime

Use `T⁸ = x` and `m ≤ T`. Then `W = x/m ≥ T⁷`, so a prime above `W^(6/7)`
is larger than `T⁶`, hence larger than `y` and every possible first factor.
This both preserves roughness and makes the map `(m,p) ↦ mp` injective.
-/

theorem Rough.mul_prime (h : Rough y m) (hp : p.Prime) (large : y < p) :
    Rough y (m * p) := by
  refine ⟨Nat.mul_pos h.pos hp.pos, ?_⟩
  intro q prime divides
  rcases prime.dvd_mul.mp divides with left | right
  · exact h.gt prime left
  · rwa [(Nat.prime_dvd_prime_iff_eq prime hp).mp right]

private theorem log_le_twice_sqrt (hx : 0 ≤ x) : log x ≤ 2 * √x := by
  have h := Real.log_le_self (Real.sqrt_nonneg x)
  rw [Real.log_sqrt hx] at h
  linarith

private theorem half_log_two : (1 : ℝ) / 2 ≤ log 2 := by
  have le := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at le
  exact le

private noncomputable def largePrimes (W : ℝ) : Finset ℕ :=
  ⌊W⌋₊.primesLE.filter fun p => W ^ ((6 : ℝ) / 7) < p

variable {T W : ℝ}

private theorem primes_lower (hw : 4 ≤ W) (hx : W ≤ x) :
    W / 4 ≤ (⌊W⌋₊.primesLE.card : ℝ) * log x := by
  have bound : 4 ≤ ⌊W⌋₊ := Nat.le_floor (by norm_num; exact hw)
  have four : (4 : ℝ) ≤ ⌊W⌋₊ := by exact_mod_cast bound
  have pos : (0 : ℝ) < ⌊W⌋₊ := by linarith
  have logPos := Real.log_pos (by linarith : (1 : ℝ) < ⌊W⌋₊)
  have chebyshev := (div_le_iff₀ logPos).mp (Chebyshev.pi_ge_of_four_le bound)
  rw [← Nat.primesLE_card_eq_primeCounting] at chebyshev
  calc
    _ ≤ (⌊W⌋₊ : ℝ) * log 2 := by
      linarith [Nat.lt_floor_add_one W, mul_le_mul_of_nonneg_left half_log_two pos.le]
    _ ≤ (⌊W⌋₊.primesLE.card : ℝ) * log ⌊W⌋₊ := chebyshev
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.log_le_log pos ((Nat.floor_le (by linarith : 0 ≤ W)).trans hx)) (Nat.cast_nonneg _)

private theorem largePrimes_lower (hw : 4 ≤ W) (hx : W ≤ x)
    (error : W ^ ((6 : ℝ) / 7) * log x ≤ W / 8) :
    W / 8 ≤ ((largePrimes W).card : ℝ) * log x := by
  let cutoff := W ^ ((6 : ℝ) / 7)
  let small := ⌊W⌋₊.primesLE.filter fun p : ℕ => ¬cutoff < p
  have sub : small ⊆ Ioc 0 ⌊cutoff⌋₊ := by
    intro p member
    obtain ⟨hp, le⟩ := mem_filter.mp member
    exact mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_floor (not_lt.mp le)⟩
  have count := card_le_card sub
  rw [Nat.card_Ioc, Nat.sub_zero] at count
  have positive : 0 < W := by linarith
  have few : (small.card : ℝ) ≤ cutoff :=
    (Nat.cast_le.mpr count).trans (Nat.floor_le (by unfold cutoff; positivity))
  have split : ((largePrimes W).card : ℝ) + small.card = ⌊W⌋₊.primesLE.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := ⌊W⌋₊.primesLE) (fun p : ℕ => cutoff < p)
  have total := primes_lower hw hx
  rw [← split, add_mul] at total
  have loss := (mul_le_mul_of_nonneg_right few (Real.log_nonneg (by linarith : 1 ≤ x))).trans error
  linarith

private theorem cofactor_bounds (hx : T ^ 8 = x)
    (hm : m ∈ roughUpTo T y) : T ^ 7 ≤ x / m ∧ x / m ≤ x := by
  obtain ⟨le, rough⟩ := mem_roughUpTo.mp hm
  have pos : (0 : ℝ) < m := Nat.cast_pos.mpr rough.pos
  have tpos : 0 < T := pos.trans_le le
  have xpos : 0 < x := hx ▸ pow_pos tpos 8
  constructor
  · rw [le_div_iff₀ pos]
    exact (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ T ^ 7)).trans_eq
      ((pow_succ T 7).symm.trans hx)
  · exact div_le_self xpos.le (Nat.one_le_cast.mpr rough.pos)

private theorem largePrimes_bounds (hT : 128 ^ 2 ≤ T) (hx : T ^ 8 = x)
    (lower : T ^ 7 ≤ W) (upper : W ≤ x) :
    T ^ 6 ≤ W ^ ((6 : ℝ) / 7) ∧ W / 8 ≤ ((largePrimes W).card : ℝ) * log x := by
  have tpos : 0 < T := by linarith
  have wpos : 0 < W := (pow_pos tpos 7).trans_le lower
  let U := W ^ ((1 : ℝ) / 7)
  have upos : 0 < U := by unfold U; positivity
  have top : U ^ 7 = W := by
    unfold U
    rw [← Real.rpow_mul_natCast wpos.le]
    norm_num
  have cutoff : U ^ 6 = W ^ ((6 : ℝ) / 7) := by
    unfold U
    rw [← Real.rpow_mul_natCast wpos.le]
    norm_num
  have le : T ≤ U := (pow_le_pow_iff_left₀ tpos.le upos.le (by decide : (7 : ℕ) ≠ 0)).mp
    (lower.trans_eq top.symm)
  have large : 4 ≤ W := calc
    _ ≤ T := by linarith
    _ ≤ T ^ 7 := le_self_pow₀ (by linarith) (by decide)
    _ ≤ _ := lower
  refine ⟨(pow_le_pow_left₀ tpos.le le 6).trans_eq cutoff, largePrimes_lower large upper ?_⟩
  have root : 128 ≤ √T := Real.le_sqrt_of_sq_le hT
  have sqrtBound := mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg T)
  rw [Real.mul_self_sqrt tpos.le] at sqrtBound
  have budget : log x ≤ U / 8 := by
    rw [← hx, Real.log_pow, Nat.cast_ofNat]
    linarith [log_le_twice_sqrt tpos.le]
  calc
    _ = U ^ 6 * log x := by rw [cutoff]
    _ ≤ U ^ 6 * (U / 8) := mul_le_mul_of_nonneg_left budget (by positivity)
    _ = U ^ 7 / 8 := by ring
    _ = W / 8 := by rw [top]

private theorem appended_prime (hT : 128 ^ 2 ≤ T) (hx : T ^ 8 = x) (hy : y ≤ T ^ 6)
    (hm : m ∈ roughUpTo T y) (hp : p ∈ largePrimes (x / m)) :
    p.Prime ∧ T < p ∧ m * p ∈ roughUpTo x y := by
  obtain ⟨lower, upper⟩ := cofactor_bounds hx hm
  obtain ⟨record, beyond⟩ := mem_filter.mp hp
  obtain ⟨fits, prime⟩ := Nat.mem_primesLE.mp record
  have rough := (mem_roughUpTo.mp hm).2
  have big := (largePrimes_bounds hT hx lower upper).1.trans_lt beyond
  have le : T ≤ T ^ 6 := le_self_pow₀ (by linarith) (by decide)
  refine ⟨prime, le.trans_lt big, mem_roughUpTo.mpr ⟨?_, rough.mul_prime prime (hy.trans_lt big)⟩⟩
  rw [Nat.cast_mul, mul_comm]
  exact (le_div_iff₀ (Nat.cast_pos.mpr rough.pos)).mp ((Nat.le_floor_iff' prime.ne_zero).mp fits)

private theorem append_count (hT : 128 ^ 2 ≤ T) (hx : T ^ 8 = x) (hy : y ≤ T ^ 6) :
    (∑ m ∈ roughUpTo T y, (largePrimes (x / m)).card) ≤ (roughUpTo x y).card := by
  let products (m : ℕ) := (largePrimes (x / m)).image (m * ·)
  have disjoint : (↑(roughUpTo T y) : Set ℕ).PairwiseDisjoint products := by
    intro m hm n hn ne
    apply disjoint_left.mpr
    intro k left right
    obtain ⟨p, hp, first⟩ := mem_image.mp left
    obtain ⟨q, hq, second⟩ := mem_image.mp right
    obtain ⟨prime, big, _⟩ := appended_prime hT hx hy hm hp
    obtain ⟨bound, rough⟩ := mem_roughUpTo.mp hn
    have divides : p ∣ n * q :=
      ⟨m, (second.trans first.symm).trans (mul_comm _ _)⟩
    have absent : ¬p ∣ n := fun h => big.not_ge
      ((Nat.cast_le.mpr (Nat.le_of_dvd rough.pos h)).trans bound)
    have same := (Nat.prime_dvd_prime_iff_eq prime (appended_prime hT hx hy hn hq).1).mp
      ((prime.dvd_mul.mp divides).resolve_left absent)
    subst q
    exact ne (Nat.mul_right_cancel prime.pos (first.trans second.symm))
  have included : (roughUpTo T y).biUnion products ⊆ roughUpTo x y := by
    intro k member
    obtain ⟨m, hm, entry⟩ := mem_biUnion.mp member
    obtain ⟨p, hp, rfl⟩ := mem_image.mp entry
    exact (appended_prime hT hx hy hm hp).2.2
  have count := card_le_card included
  rw [card_biUnion disjoint] at count
  refine le_trans (le_of_eq (sum_congr rfl ?_)) count
  intro m hm
  exact (card_image_of_injective _ (fun _ _ => Nat.mul_left_cancel
    (mem_roughUpTo.mp hm).2.pos)).symm

theorem roughUpTo_card_mul_log_ge (hT : 128 ^ 2 ≤ T) (hx : T ^ 8 = x) (hy : y ≤ T ^ 6) :
    x / 8 * (∑ m ∈ roughUpTo T y, 1 / (m : ℝ)) ≤ (roughUpTo x y).card * log x := by
  have hpos : 1 ≤ x := hx ▸ one_le_pow₀ (by linarith : 1 ≤ T)
  calc
    _ = ∑ m ∈ roughUpTo T y, x / m / 8 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ m ∈ roughUpTo T y, ((largePrimes (x / m)).card : ℝ) * log x := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨lower, upper⟩ := cofactor_bounds hx hm
      exact (largePrimes_bounds hT hx lower upper).2
    _ ≤ _ := by
      rw [← sum_mul, ← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (append_count hT hx hy))
        (Real.log_nonneg hpos)

/-- Uniform lower bound for `Φ(x,y)` when `1 ≤ y ≤ x^(3/4)`, written using
integer powers so it specializes directly to `y = d³` and `x ≥ d⁴`. -/
theorem roughUpTo_card_lower (hx : 128 ^ 16 ≤ x) (hy : 1 ≤ y) (range : y ^ 4 ≤ x ^ 3) :
    1 / 2 ^ 47 * x / log (2 * y) ≤ (roughUpTo x y).card := by
  have xpos : 0 < x := by linarith
  let T := x ^ ((1 : ℝ) / 8)
  have pos : 0 < T := by unfold T; positivity
  have top : T ^ 8 = x := by
    unfold T
    rw [← Real.rpow_mul_natCast xpos.le]
    norm_num
  have big : 128 ^ 2 ≤ T := by
    apply (pow_le_pow_iff_left₀ (by norm_num) pos.le (by decide : (8 : ℕ) ≠ 0)).mp
    rw [top, ← pow_mul]
    exact hx
  have le : y ≤ T ^ 6 := by
    apply (pow_le_pow_iff_left₀ (by linarith) (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
    rw [← pow_mul]
    exact range.trans_eq (by rw [← top, ← pow_mul])
  have mass := roughUpTo_reciprocal_lower (by linarith : 1 ≤ T) hy
  have count := roughUpTo_card_mul_log_ge big top le
  have logs : log x = 8 * log T := by rw [← top, Real.log_pow, Nat.cast_ofNat]
  have logpos := Real.log_pos (by linarith : 1 < T)
  rw [logs] at count
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 8 * log T)
  exact (le_of_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ x / 8)).trans count)

theorem roughUpTo_card_lower_rpow (hx : 128 ^ 16 ≤ x) (hy : 1 ≤ y)
    (range : y ≤ x ^ ((3 : ℝ) / 4)) :
    1 / 2 ^ 47 * x / log (2 * y) ≤ (roughUpTo x y).card := by
  refine roughUpTo_card_lower hx hy ((pow_le_pow_left₀ (by linarith) range 4).trans_eq ?_)
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ x)]
  norm_num

theorem roughUpTo_card_lower_eventually :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 1 ≤ y → y ≤ x ^ ((3 : ℝ) / 4) →
      1 / 2 ^ 47 * x / log (2 * y) ≤ (roughUpTo x y).card := by
  filter_upwards [eventually_ge_atTop (128 ^ 16 : ℝ)] with x hx
  exact fun _ hy range => roughUpTo_card_lower_rpow hx hy range

/-! ## The mean excess of the reciprocal divisor sum -/

theorem sigma_ratio_sub_one (hr : 0 < r) :
    (σ[r] : ℝ) / r - 1 = ∑ d ∈ r.divisors with 1 < d, 1 / (d : ℝ) := by
  have pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have total : (σ[r] : ℝ) / r = ∑ d ∈ r.divisors, 1 / (d : ℝ) := by
    rw [Nat.cast_sum, ← Nat.sum_div_divisors r (fun d : ℕ => (d : ℝ)), sum_div]
    refine sum_congr rfl fun d hd => ?_
    have dpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) dpos.ne']
    field_simp
  have rest : r.divisors.filter (fun d => ¬1 < d) = {1} := by
    ext d
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hd, le⟩
      have := Nat.pos_of_mem_divisors hd
      omega
    · rintro rfl
      exact ⟨Nat.mem_divisors.mpr ⟨one_dvd r, hr.ne'⟩, lt_irrefl _⟩
  rw [total, ← sum_filter_add_sum_filter_not r.divisors (fun d => 1 < d), rest]
  simp

private theorem reciprocal_square_tail {b : ℕ} (ha : 0 < a) :
    (∑ i ∈ Ioc a b, 1 / (i : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  rcases le_total b a with le | le
  · rw [Ioc_eq_empty_of_le le, sum_empty]
    positivity
  suffices (∑ i ∈ Ioc a b, 1 / (i : ℝ) ^ 2) + 1 / (b : ℝ) ≤ 1 / (a : ℝ) from
    (le_add_of_nonneg_right (by positivity)).trans this
  induction b, le using Nat.le_induction with
  | base => simp
  | succ b le ih =>
    have pos : (0 : ℝ) < b := Nat.cast_pos.mpr (ha.trans_le le)
    rw [sum_Ioc_succ_top le, Nat.cast_succ, add_assoc]
    refine le_trans (add_le_add_right ?_ _) ih
    field_simp
    linarith

private theorem large_divisors_eq (hy : 1 ≤ y) (hr : r ∈ roughUpTo R y) :
    r.divisors.filter (1 < ·) = (Ioc ⌊y⌋₊ ⌊R⌋₊).filter (· ∣ r) := by
  obtain ⟨bound, rough⟩ := mem_roughUpTo.mp hr
  ext d
  rw [mem_filter, mem_filter, mem_Ioc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨divides, _⟩, big⟩
    have lower := rough.gt (Nat.minFac_prime big.ne') ((Nat.minFac_dvd d).trans divides)
    have le : (d.minFac : ℝ) ≤ d := Nat.cast_le.mpr (Nat.minFac_le (Nat.zero_lt_of_lt big))
    exact ⟨⟨(Nat.floor_lt' (Nat.zero_lt_of_lt big).ne').mpr (lower.trans_le le),
      (Nat.le_of_dvd rough.pos divides).trans (Nat.le_floor bound)⟩, divides⟩
  · rintro ⟨⟨large, _⟩, divides⟩
    exact ⟨⟨divides, rough.pos.ne'⟩, lt_of_le_of_lt (Nat.floor_pos.mpr hy) large⟩

/-- The average in Section 5, with a finite telescoping bound on the reciprocal-square tail. -/
theorem roughUpTo_sigma_tail (hR : 0 ≤ R) (hy : 1 ≤ y) :
    (∑ r ∈ roughUpTo R y, ((σ[r] : ℝ) / r - 1)) ≤ R / ⌊y⌋₊ := by
  calc
    _ = ∑ r ∈ roughUpTo R y, ∑ d ∈ Ioc ⌊y⌋₊ ⌊R⌋₊,
        if d ∣ r then 1 / (d : ℝ) else 0 := by
      refine sum_congr rfl fun r hr => ?_
      rw [sigma_ratio_sub_one (mem_roughUpTo.mp hr).2.pos, large_divisors_eq hy hr, sum_filter]
    _ ≤ ∑ d ∈ Ioc ⌊y⌋₊ ⌊R⌋₊, R * (1 / (d : ℝ) ^ 2) := by
      rw [sum_comm]
      refine sum_le_sum fun d _ => ?_
      have sub : roughUpTo R y ⊆ Ioc 0 ⌊R⌋₊ := filter_subset _ _
      have count := card_le_card (filter_subset_filter (fun r => d ∣ r) sub)
      rw [Nat.Ioc_filter_dvd_card_eq_div] at count
      have le : (↑((roughUpTo R y).filter (d ∣ ·)).card : ℝ) ≤ R / d :=
        (Nat.cast_le.mpr count).trans (Nat.cast_div_le.trans
          (div_le_div_of_nonneg_right (Nat.floor_le hR) (Nat.cast_nonneg _)))
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ 1 / (d : ℝ))).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum, div_eq_mul_one_div R]
      exact mul_le_mul_of_nonneg_left (reciprocal_square_tail (Nat.floor_pos.mpr hy)) hR

theorem roughUpTo_sigma_tail_cube (hR : 0 ≤ R) (hd : 0 < d) :
    (∑ r ∈ roughUpTo R ((d : ℝ) ^ 3), ((σ[r] : ℝ) / r - 1)) ≤ R / (d : ℝ) ^ 3 := by
  have one : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have bound := roughUpTo_sigma_tail hR (one_le_pow₀ one (n := 3))
  simpa only [← Nat.cast_pow, Nat.floor_natCast] using bound

/-! ## Discarding factors that violate the gap -/

theorem divisor_sum_le_square (a : ℕ) : σ[a] ≤ a ^ 2 := by
  have sub : a.divisors ⊆ Ioc 0 a :=
    fun _ h => mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors h, Nat.divisor_le h⟩
  have count := card_le_card sub
  rw [Nat.card_Ioc, Nat.sub_zero] at count
  calc
    _ ≤ ∑ _d ∈ a.divisors, a := sum_le_sum fun _ h => Nat.divisor_le h
    _ = a.divisors.card * a := by simp
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ count

/-- The surviving complementary factors for `a = Kd` and roughness cutoff `d³`. -/
noncomputable def goodRoughUpTo (K d : ℕ) (R : ℝ) : Finset ℕ :=
  (roughUpTo R ((d : ℝ) ^ 3)).filter fun r => σ[K * d] * (σ[r] - r) < r

theorem mem_goodRoughUpTo :
    r ∈ goodRoughUpTo K d R ↔
      (r : ℝ) ≤ R ∧ Rough ((d : ℝ) ^ 3) r ∧ σ[K * d] * (σ[r] - r) < r := by
  rw [goodRoughUpTo, mem_filter, mem_roughUpTo, and_assoc]

private theorem bad_factor_cost (hr : 0 < r) (bad : ¬σ[a] * (σ[r] - r) < r) :
    (1 : ℝ) ≤ σ[a] * ((σ[r] : ℝ) / r - 1) := by
  have member := Nat.mem_divisors.mpr (show r ∣ r ∧ r ≠ 0 from ⟨dvd_rfl, hr.ne'⟩)
  have le : r ≤ σ[r] := single_le_sum (fun d _ => Nat.zero_le d) member
  have cost : (r : ℝ) ≤ (↑(σ[a] * (σ[r] - r) : ℕ) : ℝ) := Nat.cast_le.mpr (not_lt.mp bad)
  rw [Nat.cast_mul, Nat.cast_sub le] at cost
  have pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [div_sub_one pos.ne', ← mul_div_assoc, le_div_iff₀ pos, one_mul]
  exact cost

theorem roughUpTo_discard_le (K d : ℕ) (hR : 0 ≤ R) (hd : 0 < d) :
    (↑((roughUpTo R ((d : ℝ) ^ 3)).filter
      (fun r => ¬σ[K * d] * (σ[r] - r) < r)).card : ℝ) ≤ (K : ℝ) ^ 2 * R / d := by
  let all := roughUpTo R ((d : ℝ) ^ 3)
  let bad := all.filter (fun r => ¬σ[K * d] * (σ[r] - r) < r)
  calc
    _ = ∑ _r ∈ bad, (1 : ℝ) := by simp [bad, all]
    _ ≤ ∑ r ∈ bad, (σ[K * d] : ℝ) * ((σ[r] : ℝ) / r - 1) := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨entry, fails⟩ := mem_filter.mp hr
      exact bad_factor_cost (mem_roughUpTo.mp entry).2.pos fails
    _ ≤ ∑ r ∈ all, (σ[K * d] : ℝ) * ((σ[r] : ℝ) / r - 1) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
      intro r hr _
      rw [sigma_ratio_sub_one (mem_roughUpTo.mp hr).2.pos]
      exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => by positivity)
    _ ≤ (σ[K * d] : ℝ) * (R / (d : ℝ) ^ 3) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (roughUpTo_sigma_tail_cube hR hd) (Nat.cast_nonneg _)
    _ ≤ ((K : ℝ) * d) ^ 2 * (R / (d : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast divisor_sum_le_square (K * d)) (by positivity)
    _ = _ := by
      have pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      field_simp

/-- A finite discard bound, valid even below the asymptotic threshold. -/
theorem roughUpTo_card_le_good_add (K : ℕ) (hd : 0 < d) (hR : 0 ≤ R) :
    ((roughUpTo R ((d : ℝ) ^ 3)).card : ℝ) ≤
      (goodRoughUpTo K d R).card + (K : ℝ) ^ 2 * R / d := by
  have split := card_filter_add_card_filter_not (s := roughUpTo R ((d : ℝ) ^ 3))
    (fun r => σ[K * d] * (σ[r] - r) < r)
  rw [← split, Nat.cast_add]
  exact add_le_add_right (roughUpTo_discard_le K d hR hd) _

/-! ## Uniform count of surviving factors

For `R ≥ d⁴`, the cutoff `d³` is at most `R^(3/4)`. The initial rough count is
at least `2^(-49) R / log d`, since `log (2d³) ≤ 4 log d` for `d ≥ 2`. We lose
at most `K² R/d`, which the explicit threshold makes at most half that bound.
-/

def goodRoughThreshold (K : ℕ) : ℕ := (2 ^ 56 * K ^ 2) ^ 2

theorem goodRoughThreshold_ge (hK : 0 < K) : 128 ^ 16 ≤ goodRoughThreshold K := by
  have le : 2 ^ 56 ≤ 2 ^ 56 * K ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos hK 2)
  exact (by norm_num : (128 : ℕ) ^ 16 ≤ (2 ^ 56) ^ 2).trans (Nat.pow_le_pow_left le 2)

private theorem discard_small (hd : goodRoughThreshold K ≤ d) :
    (K : ℝ) ^ 2 * log d ≤ 1 / 2 ^ 50 * d := by
  have bound : ((2 : ℝ) ^ 56 * (K : ℝ) ^ 2) ^ 2 ≤ d := by
    unfold goodRoughThreshold at hd
    exact_mod_cast hd
  have le := mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le bound) (Real.sqrt_nonneg d)
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at le
  have small := mul_le_mul_of_nonneg_left
    (log_le_twice_sqrt (Nat.cast_nonneg d)) (sq_nonneg (K : ℝ))
  linarith only [le, small, Nat.cast_nonneg (α := ℝ) d]

theorem roughUpTo_cube_card_lower (hd : 2 ≤ d) (large : 128 ^ 16 ≤ R)
    (fits : (d : ℝ) ^ 4 ≤ R) :
    1 / 2 ^ 49 * R / log d ≤ (roughUpTo R ((d : ℝ) ^ 3)).card := by
  have two : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have pos : (0 : ℝ) < d := by linarith
  have rpos : 0 < R := by linarith
  have cube : 1 ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have range : ((d : ℝ) ^ 3) ^ 4 ≤ R ^ 3 := by
    have h := pow_le_pow_left₀ (by positivity) fits 3
    rw [← pow_mul] at h ⊢
    exact h
  have logpos := Real.log_pos (by linarith : 1 < 2 * (d : ℝ) ^ 3)
  have logs : log (2 * (d : ℝ) ^ 3) ≤ 4 * log d := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_log (by norm_num) two]
  calc
    _ = 1 / 2 ^ 47 * R / (4 * log d) := by ring
    _ ≤ 1 / 2 ^ 47 * R / log (2 * (d : ℝ) ^ 3) :=
      div_le_div_of_nonneg_left (by positivity) logpos logs
    _ ≤ _ := roughUpTo_card_lower large cube range

/-- For each fixed positive integer `K` this holds for every `d` above an explicit
threshold and simultaneously for every real `R ≥ d⁴`. -/
theorem goodRoughUpTo_card_lower (hK : 0 < K) (hd : goodRoughThreshold K ≤ d)
    (hR : (d : ℝ) ^ 4 ≤ R) :
    1 / 2 ^ 50 * R / log d ≤ (goodRoughUpTo K d R).card := by
  have large := (goodRoughThreshold_ge hK).trans hd
  have two := (by norm_num : (2 : ℕ) ≤ 128 ^ 16).trans large
  have pos : 0 < d := by omega
  have dpos : (0 : ℝ) < d := Nat.cast_pos.mpr pos
  have one : (1 : ℝ) < d := by exact_mod_cast (show 1 < d from two)
  have fits : (d : ℝ) ≤ R := (le_self_pow₀ one.le (by decide : (4 : ℕ) ≠ 0)).trans hR
  have rpos : 0 < R := dpos.trans_le fits
  have start : 128 ^ 16 ≤ R := (show (128 : ℝ) ^ 16 ≤ d by exact_mod_cast large).trans fits
  have initial := roughUpTo_cube_card_lower two start hR
  have loss : (K : ℝ) ^ 2 * R / d ≤ 1 / 2 ^ 50 * R / log d := by
    rw [div_le_div_iff₀ dpos (Real.log_pos one)]
    linarith only [mul_le_mul_of_nonneg_right (discard_small hd) rpos.le]
  have bound := initial.trans ((roughUpTo_card_le_good_add K pos rpos.le).trans
    (add_le_add_right loss _))
  have split : 1 / 2 ^ 49 * R / log d =
      1 / 2 ^ 50 * R / log d + 1 / 2 ^ 50 * R / log d := by ring
  rw [split] at bound
  exact le_of_add_le_add_right bound

theorem goodRoughUpTo_card_lower_eventually (hK : 0 < K) :
    ∀ᶠ d : ℕ in atTop, ∀ R : ℝ, (d : ℝ) ^ 4 ≤ R →
      1 / 2 ^ 50 * R / log d ≤ (goodRoughUpTo K d R).card := by
  filter_upwards [eventually_ge_atTop (goodRoughThreshold K)] with d hd
  exact fun _ hR => goodRoughUpTo_card_lower hK hd hR

/-! ## Passing from pairs to distinct integers -/

theorem goodRoughUpTo_prefix_of_le {t : ℝ} (ht : t ≤ (d : ℝ) ^ 2) (dense : TDense t d)
    (hr : r ∈ goodRoughUpTo K d R) : IsDensePrefix t (d * r) d r := by
  have cutoff : t * (d : ℝ) ≤ (d : ℝ) ^ 3 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)
  exact ⟨rfl, dense, (mem_goodRoughUpTo.mp hr).2.1.mono cutoff⟩

/-- The surviving factor starts strictly beyond the maximal 11-dense prefix. -/
theorem goodRoughUpTo_prefix (hd : 4 ≤ d) (dense : TDense 11 d)
    (hr : r ∈ goodRoughUpTo K d R) : IsDensePrefix 11 (d * r) d r := by
  have big : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have square : (11 : ℝ) ≤ (d : ℝ) ^ 2 :=
    (by norm_num : (11 : ℝ) ≤ 4 ^ 2).trans (pow_le_pow_left₀ (by norm_num) big 2)
  exact goodRoughUpTo_prefix_of_le square dense hr

theorem goodRoughUpTo_mul_inj {e s : ℕ} {S : ℝ} (hd : 4 ≤ d) (he : 4 ≤ e)
    (left : TDense 11 d) (right : TDense 11 e)
    (hr : r ∈ goodRoughUpTo K d R) (hs : s ∈ goodRoughUpTo K e S) (eq : d * r = e * s) :
    d = e ∧ r = s := by
  have second := goodRoughUpTo_prefix he right hs
  rw [← eq] at second
  exact (goodRoughUpTo_prefix hd left hr).unique (by norm_num) second

/-- Distinct products from an arbitrary finite set of first factors, with a
common multiplier `K`. A cutoff `Z` on `dr` places every product below `KZ`. -/
noncomputable def goodRoughProducts (K : ℕ) (Z : ℝ) (D : Finset ℕ) : Finset ℕ :=
  D.biUnion fun d => (goodRoughUpTo K d (Z / d)).image (fun r => K * d * r)

variable {t Z : ℝ} {D : Finset ℕ}

theorem mem_goodRoughProducts :
    n ∈ goodRoughProducts K Z D ↔
      ∃ d ∈ D, ∃ r ∈ goodRoughUpTo K d (Z / d), K * d * r = n := by
  simp only [goodRoughProducts, mem_biUnion, mem_image]

theorem goodRoughProducts_card_eq (hK : 0 < K) (ht : 2 ≤ t)
    (dense : ∀ d ∈ D, TDense t d) (cutoff : ∀ d ∈ D, t ≤ (d : ℝ) ^ 2) :
    (goodRoughProducts K Z D).card = ∑ d ∈ D, (goodRoughUpTo K d (Z / d)).card := by
  rw [goodRoughProducts, card_biUnion]
  · refine sum_congr rfl fun d hd => card_image_of_injective _ ?_
    exact fun _ _ => Nat.mul_left_cancel (Nat.mul_pos hK (dense d hd).pos)
  · intro d hd e he ne
    apply disjoint_left.mpr
    intro k first second
    obtain ⟨r, hr, left⟩ := mem_image.mp first
    obtain ⟨s, hs, right⟩ := mem_image.mp second
    have eq := left.trans right.symm
    rw [mul_assoc K d r, mul_assoc K e s] at eq
    have same := Nat.mul_left_cancel hK eq
    have a := goodRoughUpTo_prefix_of_le (cutoff d hd) (dense d hd) hr
    have b := goodRoughUpTo_prefix_of_le (cutoff e he) (dense e he) hs
    rw [← same] at b
    exact ne (a.unique ht b).1

/-- A form ready for summing over a dense slice: the required room `Z/d ≥ d⁴`
is stated as `d⁵ ≤ Z`, and no distinctness assumption on products is needed. -/
theorem goodRoughProducts_card_lower (hK : 0 < K) (ht : 2 ≤ t)
    (dense : ∀ d ∈ D, TDense t d) (cutoff : ∀ d ∈ D, t ≤ (d : ℝ) ^ 2)
    (large : ∀ d ∈ D, goodRoughThreshold K ≤ d) (fits : ∀ d ∈ D, (d : ℝ) ^ 5 ≤ Z) :
    1 / 2 ^ 50 * Z * (∑ d ∈ D, 1 / ((d : ℝ) * log d)) ≤ (goodRoughProducts K Z D).card := by
  rw [goodRoughProducts_card_eq hK ht dense cutoff, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun d hd => ?_
  have room : (d : ℝ) ^ 4 ≤ Z / d := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (dense d hd).pos), ← pow_succ]
    exact fits d hd
  calc
    _ = 1 / 2 ^ 50 * (Z / d) / log d := by ring
    _ ≤ _ := goodRoughUpTo_card_lower hK (large d hd) room

#print axioms roughUpTo_reciprocal_mul_V
#print axioms roughUpTo_reciprocal_lower
#print axioms roughUpTo_card_mul_log_ge
#print axioms roughUpTo_card_lower
#print axioms roughUpTo_card_lower_rpow
#print axioms roughUpTo_card_lower_eventually
#print axioms roughUpTo_sigma_tail
#print axioms roughUpTo_sigma_tail_cube
#print axioms divisor_sum_le_square
#print axioms roughUpTo_discard_le
#print axioms roughUpTo_card_le_good_add
#print axioms roughUpTo_cube_card_lower
#print axioms goodRoughUpTo_card_lower
#print axioms goodRoughUpTo_card_lower_eventually
#print axioms goodRoughUpTo_mul_inj
#print axioms goodRoughProducts_card_eq
#print axioms goodRoughProducts_card_lower

end Sidep.ShiftedDivisors
