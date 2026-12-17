module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
The exact odd-part reduction for OEIS A396949. No logarithmic rounding is
used: the cutoff is a natural number. The analytic saddle-point estimate
in the accompanying paper is not assumed in the arithmetic theorems.
-/

@[expose] public section

namespace Sidep.PrimeBalance

open Finset

def bigOmega (number : ℕ) : ℕ :=
  ∑ prime ∈ number.primeFactors, number.factorization prime

def primeSum (number : ℕ) : ℕ :=
  ∑ prime ∈ number.primeFactors, prime

def member (number : ℕ) : Prop :=
  0 < number ∧ number.primeFactors.card + bigOmega number = primeSum number

def balance (number : ℕ) : ℤ :=
  (primeSum number : ℤ) - number.primeFactors.card - bigOmega number

def evenLift (oddPart : ℕ) : ℕ :=
  2 ^ ((balance oddPart).toNat + 1) * oddPart

theorem membership {number : ℕ} :
    member number ↔ 0 < number ∧ balance number = 0 := by
  unfold member balance
  omega

private theorem no_two {oddPart : ℕ} (odd : Odd oddPart) :
    ¬ 2 ∣ oddPart :=
  Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp odd)

private theorem odd_pos {oddPart : ℕ} (odd : Odd oddPart) : 0 < oddPart := by
  have := Nat.odd_iff.mp odd
  omega

theorem two_exponent {oddPart : ℕ} (odd : Odd oddPart) (power : ℕ) :
    (2 ^ power * oddPart).factorization 2 = power := by
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (odd_pos odd).ne',
    Nat.prime_two.factorization_pow, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (no_two odd), Nat.add_zero]

theorem balance_after_lift {oddPart power : ℕ} (odd : Odd oddPart) (positive : power ≠ 0) :
    balance (2 ^ power * oddPart) = balance oddPart + 1 - power := by
  have fresh : 2 ∉ oddPart.primeFactors := by
    intro contains
    exact no_two odd (Nat.mem_primeFactors.mp contains).2.1
  have support : (2 ^ power * oddPart).primeFactors = insert 2 oddPart.primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ (by decide)) (odd_pos odd).ne',
      Nat.primeFactors_pow _ positive, Nat.prime_two.primeFactors, Finset.singleton_union]
  have exponents : bigOmega (2 ^ power * oddPart) = power + bigOmega oddPart := by
    unfold bigOmega
    rw [support, sum_insert fresh, two_exponent odd]
    congr 1
    apply sum_congr rfl
    intro prime contains
    have distinct : 2 ≠ prime := by
      intro same
      exact fresh (same.symm ▸ contains)
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (odd_pos odd).ne',
      Nat.prime_two.factorization_pow, Finsupp.add_apply, Finsupp.single_eq_of_ne distinct.symm,
      zero_add]
  unfold balance primeSum
  rw [support, sum_insert fresh, card_insert_of_notMem fresh, exponents]
  omega

theorem even_criterion {oddPart power : ℕ} (odd : Odd oddPart) (positive : power ≠ 0) :
    member (2 ^ power * oddPart) ↔
      0 ≤ balance oddPart ∧ power = (balance oddPart).toNat + 1 := by
  rw [membership, balance_after_lift odd positive]
  have : 0 < 2 ^ power * oddPart := Nat.mul_pos (by positivity) (odd_pos odd)
  omega

noncomputable def members (limit : ℕ) : Finset ℕ := by
  classical
  exact (range (limit + 1)).filter member

noncomputable def oddMembers (limit : ℕ) : Finset ℕ := by
  classical
  exact (range (limit + 1)).filter fun number => Odd number ∧ balance number = 0

noncomputable def validLifts (limit : ℕ) : Finset ℕ := by
  classical
  exact (range (limit + 1)).filter fun part =>
    Odd part ∧ 0 ≤ balance part ∧ evenLift part ≤ limit

theorem lift_injective {first second : ℕ} (hFirst : Odd first) (hSecond : Odd second)
    (same : evenLift first = evenLift second) : first = second := by
  unfold evenLift at same
  have powerEq := congrArg (fun number : ℕ => number.factorization 2) same
  rw [two_exponent hFirst, two_exponent hSecond] at powerEq
  rw [powerEq] at same
  exact Nat.mul_left_cancel (by positivity) same

theorem exact_count (limit : ℕ) :
    (members limit).card = (validLifts limit).card + (oddMembers limit).card := by
  classical
  have oddPart : ((members limit).filter (fun n => ¬ Even n)) = oddMembers limit := by
    ext number
    simp only [members, oddMembers, mem_filter, membership, Nat.not_even_iff_odd]
    exact ⟨fun ⟨⟨within, _, zero⟩, odd⟩ => ⟨within, odd, zero⟩,
      fun ⟨within, odd, zero⟩ => ⟨⟨within, odd_pos odd, zero⟩, odd⟩⟩
  have evenPart : (validLifts limit).card = ((members limit).filter Even).card := by
    refine card_bij (fun part _ => evenLift part) ?_ ?_ ?_
    · intro part valid
      obtain ⟨_, odd, nonneg, bound⟩ := mem_filter.mp valid
      have membershipLift : member (evenLift part) :=
        (even_criterion odd (Nat.succ_ne_zero _)).mpr ⟨nonneg, rfl⟩
      have even : Even (evenLift part) := by
        rw [even_iff_two_dvd]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero _)) _
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), membershipLift⟩, even⟩
    · intro first validFirst second validSecond same
      exact lift_injective (mem_filter.mp validFirst).2.1 (mem_filter.mp validSecond).2.1 same
    · intro number valid
      obtain ⟨inMembers, even⟩ := mem_filter.mp valid
      obtain ⟨within, balanced⟩ := mem_filter.mp inMembers
      have bound := mem_range.mp within
      obtain ⟨power, part, odd, decomposition⟩ := Nat.exists_eq_two_pow_mul_odd balanced.1.ne'
      have positive : power ≠ 0 := by
        intro zero
        simp [zero] at decomposition
        exact Nat.not_even_iff_odd.mpr odd (decomposition ▸ even)
      rw [decomposition, even_criterion odd positive] at balanced
      have partBound : part ≤ number := decomposition.symm ▸ Nat.le_mul_of_pos_left _ (by positivity)
      have lifts : evenLift part = number := by
        unfold evenLift
        rw [← balanced.2, ← decomposition]
      refine ⟨part, ?_, lifts⟩
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), odd, balanced.1, by omega⟩
  rw [evenPart, ← oddPart, card_filter_add_card_filter_not]

/- `under limit part exponent` means `part * 2^exponent ≤ limit` even for a
negative exponent. Cross-multiplication keeps the comparison exact. -/
def under (limit part : ℕ) (exponent : ℤ) : Prop :=
  2 ^ exponent.toNat * part ≤ limit * 2 ^ (-exponent).toNat

private theorem cube_bound {limit part : ℕ} {exponent : ℤ}
    (odd : Odd part) (bound : under limit part exponent)
    (higher : balance part ≤ exponent) : part ≤ limit ^ 3 := by
  have support : part.primeFactors.card ≤ primeSum part := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun prime contains => (Nat.prime_of_mem_primeFactors contains).pos
  have size : 3 ^ bigOmega part ≤ part := by
    unfold bigOmega
    rw [← prod_pow_eq_pow_sum]
    have product := Nat.prod_factorization_pow_eq_self (odd_pos odd).ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at product
    apply le_trans _ product.le
    apply prod_le_prod
    intro prime contains
    apply Nat.pow_le_pow_left
    have lower := (Nat.prime_of_mem_primeFactors contains).two_le
    have distinct : prime ≠ 2 := by
      rintro rfl
      exact no_two odd (Nat.mem_primeFactors.mp contains).2.1
    omega
  have powerBound : (-exponent).toNat ≤ bigOmega part := by
    unfold balance at higher
    omega
  have factor : (2 ^ (-exponent).toNat) ^ 3 ≤ part ^ 2 := by
    calc
      _ ≤ (2 ^ bigOmega part) ^ 3 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) powerBound) _
      _ = (2 ^ 3) ^ bigOmega part := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (3 ^ 2) ^ bigOmega part := Nat.pow_le_pow_left (by decide) _
      _ = (3 ^ bigOmega part) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ part ^ 2 := Nat.pow_le_pow_left size _
  have within : part ≤ limit * 2 ^ (-exponent).toNat :=
    (Nat.le_mul_of_pos_left part (Nat.pow_pos (by decide))).trans bound
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (odd_pos odd) (n := 2))
  calc
    part * part ^ 2 = part ^ 3 := by rw [mul_comm, ← pow_succ]
    _ ≤ (limit * 2 ^ (-exponent).toNat) ^ 3 := Nat.pow_le_pow_left within _
    _ = limit ^ 3 * (2 ^ (-exponent).toNat) ^ 3 := mul_pow _ _ _
    _ ≤ limit ^ 3 * part ^ 2 := Nat.mul_le_mul_left _ factor

noncomputable def relaxed (limit : ℕ) : Finset ℕ := by
  classical
  exact (range (limit ^ 3 + 1)).filter fun part =>
    Odd part ∧ under limit part (balance part + 1)

noncomputable def exceptional (limit : ℕ) : Finset ℕ := by
  classical
  exact (range (limit ^ 3 + 1)).filter fun part =>
    Odd part ∧ balance part ≤ 0 ∧ under limit part (balance part)

theorem in_relaxed {part limit : ℕ} :
    part ∈ relaxed limit ↔ Odd part ∧ under limit part (balance part + 1) := by
  classical
  rw [relaxed, mem_filter, mem_range]
  exact ⟨fun record => record.2, fun record =>
    ⟨Nat.lt_succ_of_le (cube_bound record.1 record.2 (by omega)), record⟩⟩

theorem in_exceptional {part limit : ℕ} :
    part ∈ exceptional limit ↔ Odd part ∧ balance part ≤ 0 ∧ under limit part (balance part) := by
  classical
  rw [exceptional, mem_filter, mem_range]
  exact ⟨fun record => record.2, fun record =>
    ⟨Nat.lt_succ_of_le (cube_bound record.1 record.2.2 le_rfl), record⟩⟩

private theorem under_positive {limit part : ℕ} (nonneg : 0 ≤ balance part) :
    under limit part (balance part + 1) ↔ evenLift part ≤ limit := by
  have zero : (-(balance part + 1)).toNat = 0 := by omega
  rw [under, zero, pow_zero, mul_one, Int.toNat_add nonneg (by decide : (0 : ℤ) ≤ 1)]
  rfl

theorem finite_error (limit : ℕ) :
    |((members limit).card : ℝ) - (relaxed limit).card| ≤ (exceptional limit).card := by
  classical
  have inside : validLifts limit ⊆ relaxed limit := by
    intro part valid
    obtain ⟨_, odd, nonneg, fits⟩ := mem_filter.mp valid
    exact in_relaxed.mpr ⟨odd, (under_positive nonneg).mpr fits⟩
  have lost : relaxed limit \ validLifts limit ⊆ exceptional limit := by
    intro part missing
    obtain ⟨within, invalid⟩ := mem_sdiff.mp missing
    obtain ⟨odd, fits⟩ := in_relaxed.mp within
    have negative : balance part < 0 := by
      by_contra! nonneg
      have bound := (under_positive nonneg).mp fits
      have smaller : part ≤ evenLift part := Nat.le_mul_of_pos_left _ (by positivity)
      exact invalid (mem_filter.mpr ⟨mem_range.mpr (by omega), odd, nonneg, bound⟩)
    refine in_exceptional.mpr ⟨odd, negative.le, ?_⟩
    unfold under at *
    have zero : (balance part + 1).toNat = 0 := by omega
    have zero' : (balance part).toNat = 0 := by omega
    rw [zero] at fits
    rw [zero']
    exact fits.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have extra : oddMembers limit ⊆ exceptional limit := by
    intro part record
    obtain ⟨within, odd, zero⟩ := mem_filter.mp record
    refine in_exceptional.mpr ⟨odd, zero.le, ?_⟩
    simpa [under, zero] using Nat.le_of_lt_succ (mem_range.mp within)
  have discarded := card_le_card lost
  have added := card_le_card extra
  have split := card_sdiff_add_card_eq_card inside
  rw [abs_le, exact_count]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact_mod_cast (show (relaxed limit).card ≤
      (validLifts limit).card + (oddMembers limit).card + (exceptional limit).card by omega)
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show (validLifts limit).card + (oddMembers limit).card ≤
      (exceptional limit).card + (relaxed limit).card by omega)

open Asymptotics Filter

/-- Transfer only. The local estimate and the small exceptional count are
explicit hypotheses here, proved analytically in the manuscript. -/
theorem transfer {mainTerm : ℕ → ℝ}
    (localEstimate : (fun limit => ((relaxed limit).card : ℝ)) ~[atTop] mainTerm)
    (tail : (fun limit => ((exceptional limit).card : ℝ)) =o[atTop] mainTerm) :
    (fun limit => ((members limit).card : ℝ)) ~[atTop] mainTerm := by
  have error : (fun limit => ((members limit).card : ℝ) - (relaxed limit).card)
      =O[atTop] (fun limit => ((exceptional limit).card : ℝ)) := by
    apply isBigO_of_le
    intro limit
    rw [Real.norm_eq_abs, Real.norm_natCast]
    exact finite_error limit
  apply (localEstimate.add_isLittleO (error.trans_isLittleO tail)).congr_left
  exact Eventually.of_forall fun limit => by simp

#print axioms even_criterion
#print axioms exact_count
#print axioms in_relaxed
#print axioms in_exceptional
#print axioms finite_error
#print axioms transfer

end Sidep.PrimeBalance
