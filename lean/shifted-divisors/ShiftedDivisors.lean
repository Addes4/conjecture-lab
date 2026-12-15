module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime

/-!
The question in OEIS A125225 is about representing n - 1, not n.
All sets of divisors below are finite sets, so repetitions are impossible.
-/

@[expose] public section

namespace Sidep.ShiftedDivisors

open Finset

def representable (number target : ℕ) : Prop :=
  ∃ chosen : Finset ℕ, chosen ⊆ number.divisors ∧ ∑ d ∈ chosen, d = target

def properSum (number target : ℕ) : Prop :=
  ∃ chosen : Finset ℕ, chosen ⊆ number.properDivisors ∧ ∑ d ∈ chosen, d = target

def oddAbundant (number : ℕ) : Prop :=
  Odd number ∧ 2 * number < ∑ d ∈ number.divisors, d

/-- Every divisor not divisible by p already divides the cofactor,
even if p divides that cofactor too. -/
theorem residue_witness {m p offset : ℕ} (prime : p.Prime)
    {chosen : Finset ℕ} (subset : chosen ⊆ (m * p).divisors)
    (congruence : p ∣ offset + ∑ d ∈ chosen, d) :
    ∃ small : Finset ℕ, small ⊆ m.divisors ∧ p ∣ offset + ∑ d ∈ small, d := by
  refine ⟨chosen.filter (fun d => ¬p ∣ d), ?_, ?_⟩
  · intro divisor member
    obtain ⟨inSet, notDivisible⟩ := mem_filter.mp member
    obtain ⟨divides, nonzero⟩ := Nat.mem_divisors.mp (subset inSet)
    have coprime := (prime.coprime_iff_not_dvd.mpr notDivisible).symm
    exact Nat.mem_divisors.mpr ⟨coprime.dvd_of_dvd_mul_right divides,
      fun zero => nonzero (by simp [zero])⟩
  · have removed : p ∣ ∑ d ∈ chosen with p ∣ d, d :=
      dvd_sum fun _ member => (mem_filter.mp member).2
    have split := sum_filter_add_sum_filter_not chosen (fun d => p ∣ d) (fun d => d)
    have equation : (offset + ∑ d ∈ chosen, d) - (∑ d ∈ chosen with p ∣ d, d) =
        offset + ∑ d ∈ chosen with ¬p ∣ d, d := by omega
    rw [← equation]
    exact Nat.dvd_sub congruence removed

theorem obstruction {m p offset : ℕ} (prime : p.Prime)
    (positive : 0 < offset) (fits : offset ≤ m * p)
    (gap : offset + (∑ d ∈ m.divisors, d) < p) :
    ¬ representable (m * p) (m * p - offset) := by
  rintro ⟨chosen, subset, total⟩
  have congruence : p ∣ offset + ∑ d ∈ chosen, d := by
    rw [total, Nat.add_sub_of_le fits]
    exact Nat.dvd_mul_left _ _
  obtain ⟨small, included, divisible⟩ := residue_witness prime subset congruence
  have lower := Nat.le_of_dvd (Nat.add_pos_left positive _) divisible
  have upper : ∑ d ∈ small, d ≤ ∑ d ∈ m.divisors, d := sum_le_sum_of_subset included
  omega

theorem sigma945 : ∑ d ∈ (945 : ℕ).divisors, d = 1920 := by decide +kernel

theorem divisorSum {p : ℕ} (prime : p.Prime) (large : 1921 < p) :
    ∑ d ∈ (945 * p).divisors, d = 1920 * (1 + p) := by
  have coprime : Nat.Coprime 945 p := by
    rw [Nat.coprime_comm, prime.coprime_iff_not_dvd]
    intro divides
    have := Nat.le_of_dvd (by decide : 0 < 945) divides
    omega
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime coprime,
    ArithmeticFunction.sigma_one_apply, sigma945,
    ArithmeticFunction.sigma_one_apply, prime.divisors, sum_pair (by omega : 1 ≠ p)]

theorem family {p : ℕ} (prime : p.Prime) (large : 1921 < p) :
    oddAbundant (945 * p) ∧ ¬ representable (945 * p) (945 * p - 1) := by
  constructor
  · constructor
    · exact Nat.odd_mul.mpr ⟨by decide, prime.odd_of_ne_two (by omega)⟩
    · rw [divisorSum prime large]
      omega
  · exact obstruction prime (by decide) (by omega) (by rw [sigma945]; omega)

theorem counterexample :
    oddAbundant 1824795 ∧ ¬ representable 1824795 1824794 :=
  family (p := 1931) (by norm_num) (by decide)

theorem no_inclusion :
    ¬ ∀ n : ℕ, oddAbundant n → representable n (n - 1) :=
  fun inclusion => counterexample.2 (inclusion _ counterexample.1)

theorem unbounded_counterexamples (limit : ℕ) :
    ∃ n > limit, oddAbundant n ∧ ¬ representable n (n - 1) := by
  obtain ⟨p, large, prime⟩ := Nat.exists_infinite_primes (limit + 1922)
  exact ⟨945 * p, by omega, family prime (by omega)⟩

theorem scale {m target p : ℕ} (positive : 0 < p) (base : properSum m target) :
    ∃ chosen : Finset ℕ, chosen ⊆ (m * p).properDivisors ∧
      (∀ d ∈ chosen, p ∣ d) ∧ ∑ d ∈ chosen, d = target * p := by
  obtain ⟨original, proper, total⟩ := base
  refine ⟨original.image (fun d => d * p), ?_, ?_, ?_⟩
  · intro divisor member
    obtain ⟨d, included, rfl⟩ := mem_image.mp member
    obtain ⟨divides, small⟩ := Nat.mem_properDivisors.mp (proper included)
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right divides _, Nat.mul_lt_mul_of_pos_right small positive⟩
  · intro divisor member
    obtain ⟨d, _, rfl⟩ := mem_image.mp member
    exact Nat.dvd_mul_left _ _
  · rw [sum_image (fun _ _ _ _ same => Nat.mul_right_cancel positive same), ← total, sum_mul]

/-- The bound in the divisibility obstruction is tight for every prime in the family. -/
theorem sharp_gap {p : ℕ} (prime : p.Prime) (large : 1921 < p) :
    representable (945 * p) (945 * p - (p - 1920)) ∧
      ∀ shift : ℕ, 0 < shift → shift < p - 1920 →
        ¬ representable (945 * p) (945 * p - shift) := by
  constructor
  · have seed : properSum 945 944 := by
      let chosen : Finset ℕ := {9, 21, 27, 35, 45, 63, 105, 135, 189, 315}
      have bounds : ∀ d ∈ chosen, d ∣ 945 ∧ d < 945 := by unfold chosen; decide +kernel
      exact ⟨chosen, fun _ hd => Nat.mem_properDivisors.mpr (bounds _ hd),
        by unfold chosen; decide +kernel⟩
    obtain ⟨selected, proper, multiples, total⟩ := scale prime.pos seed
    have disjoint : Disjoint (945 : ℕ).divisors selected := by
      apply disjoint_left.mpr
      intro divisor old new
      have upper := Nat.divisor_le old
      have lower := Nat.le_of_dvd (Nat.pos_of_mem_divisors old) (multiples divisor new)
      omega
    have initial := Nat.divisors_subset_of_dvd
      (Nat.mul_ne_zero (by decide : (945 : ℕ) ≠ 0) prime.ne_zero) (Nat.dvd_mul_right 945 p)
    refine ⟨_, union_subset initial (proper.trans Nat.properDivisors_subset_divisors), ?_⟩
    rw [sum_union disjoint, sigma945, total]
    omega
  · intro shift positive small
    exact obstruction prime positive (by omega) (by rw [sigma945]; omega)

theorem first_deficit :
    representable 1824795 (1824795 - 11) ∧
      ∀ shift : ℕ, 0 < shift → shift < 11 →
        ¬ representable 1824795 (1824795 - shift) :=
  sharp_gap (p := 1931) (by norm_num) (by decide)

theorem semiperfect_multiple {p : ℕ} (positive : 0 < p) :
    properSum (945 * p) (945 * p) := by
  have seed : properSum 945 945 := by
    let chosen : Finset ℕ := {1, 5, 7, 9, 15, 21, 35, 45, 63, 105, 135, 189, 315}
    have bounds : ∀ d ∈ chosen, d ∣ 945 ∧ d < 945 := by unfold chosen; decide +kernel
    exact ⟨chosen, fun _ hd => Nat.mem_properDivisors.mpr (bounds _ hd),
      by unfold chosen; decide +kernel⟩
  obtain ⟨selected, proper, _, total⟩ := scale positive seed
  exact ⟨selected, proper, total⟩

/-- This is not an odd weird number: the unshifted target is attainable. -/
theorem semiperfect : properSum 1824795 1824795 :=
  semiperfect_multiple (p := 1931) (by decide)

def outsideSum (number modulus : ℕ) : ℕ :=
  ∑ d ∈ number.divisors with ¬modulus ∣ d, d

private theorem outside_bound {number : ℕ} (modulus : ℕ) {chosen : Finset ℕ}
    (subset : chosen ⊆ number.divisors) :
    (∑ d ∈ chosen with ¬modulus ∣ d, d) ≤ outsideSum number modulus :=
  sum_le_sum_of_subset (filter_subset_filter _ subset)

/-- No small negative shift can be reached, even modulo the number. -/
theorem no_negative_shift {number modulus width offset : ℕ}
    (divides : modulus ∣ number) (gap : width + outsideSum number modulus < modulus)
    (positive : 0 < offset) (bounded : offset ≤ width) {chosen : Finset ℕ}
    (subset : chosen ⊆ number.divisors) : ¬ number ∣ offset + ∑ d ∈ chosen, d := by
  intro multiple
  have divisible := dvd_trans divides multiple
  have removed : modulus ∣ ∑ d ∈ chosen with modulus ∣ d, d :=
    dvd_sum fun _ member => (mem_filter.mp member).2
  have split := sum_filter_add_sum_filter_not chosen (fun d => modulus ∣ d) (fun d => d)
  have difference := Nat.dvd_sub divisible removed
  have upper := outside_bound modulus subset
  have := Nat.le_of_dvd (by omega) difference
  omega

private theorem remainder {modulus large small : ℕ} (divides : modulus ∣ large)
    (below : small < modulus) : (large + small) % modulus = small := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd divides, zero_add,
    Nat.mod_eq_of_lt below, Nat.mod_eq_of_lt below]

theorem exact_split {number modulus width offset : ℕ}
    (divides : modulus ∣ number) (gap : width + outsideSum number modulus < modulus)
    (bounded : offset ≤ width) {chosen : Finset ℕ} (subset : chosen ⊆ number.divisors)
    (total : ∑ d ∈ chosen, d = number + offset) :
    (∑ d ∈ chosen with modulus ∣ d, d) = number ∧
    (∑ d ∈ chosen with ¬modulus ∣ d, d) = offset := by
  have large : modulus ∣ ∑ d ∈ chosen with modulus ∣ d, d :=
    dvd_sum fun _ member => (mem_filter.mp member).2
  have small := outside_bound modulus subset
  have split := sum_filter_add_sum_filter_not chosen (fun d => modulus ∣ d) (fun d => d)
  have residues := congrArg (fun amount => amount % modulus) (split.trans total)
  rw [remainder large (by omega), remainder divides (by omega)] at residues
  omega

theorem positive_shift {number modulus width offset : ℕ}
    (positive : 0 < number) (divides : modulus ∣ number)
    (gap : width + outsideSum number modulus < modulus) (bounded : offset ≤ width) :
    properSum number (number + offset) ↔
      properSum number number ∧ representable number offset := by
  constructor
  · rintro ⟨chosen, subset, total⟩
    have allDivisors := subset.trans Nat.properDivisors_subset_divisors
    obtain ⟨first, second⟩ := exact_split divides gap bounded allDivisors total
    exact ⟨⟨_, (filter_subset _ _).trans subset, first⟩,
      ⟨_, (filter_subset _ _).trans allDivisors, second⟩⟩
  · rintro ⟨⟨main, mainSet, mainTotal⟩, ⟨extra, extraSet, extraTotal⟩⟩
    have large := (exact_split divides gap (Nat.zero_le width)
      (mainSet.trans Nat.properDivisors_subset_divisors) (by simpa using mainTotal)).1
    have small : ∀ d ∈ extra, d < modulus := by
      intro divisor member
      have below : divisor ≤ ∑ d ∈ extra, d := single_le_sum (fun d _ => Nat.zero_le d) member
      omega
    have proper : extra ⊆ number.properDivisors := by
      intro divisor member
      exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (extraSet member)).1,
        (small divisor member).trans_le (Nat.le_of_dvd positive divides)⟩
    have apart : Disjoint (main.filter (fun d => modulus ∣ d)) extra := by
      apply disjoint_left.mpr
      intro divisor fromMain fromExtra
      have lower := Nat.le_of_dvd (Nat.pos_of_mem_divisors (extraSet fromExtra))
        (mem_filter.mp fromMain).2
      exact (small divisor fromExtra).not_ge lower
    have included := (filter_subset (fun d => modulus ∣ d) main).trans mainSet
    refine ⟨_, union_subset included proper, ?_⟩
    rw [sum_union apart, large, extraTotal]

noncomputable def choices (allowed : Finset ℕ) (target : ℕ) :=
  allowed.powerset.filter fun selected => (∑ d ∈ selected, d) = target

private theorem mem_choices {allowed selected : Finset ℕ} {target : ℕ} :
    selected ∈ choices allowed target ↔ selected ⊆ allowed ∧ ∑ d ∈ selected, d = target := by
  rw [choices, mem_filter, mem_powerset]

/-- The positive-shift identity holds with multiplicities, not just for existence.
The inverse maps split at the modulus and take the union, respectively. -/
theorem representation_product {number modulus width offset : ℕ}
    (positive : 0 < number) (divides : modulus ∣ number)
    (gap : width + outsideSum number modulus < modulus) (bounded : offset ≤ width) :
    (choices number.properDivisors (number + offset)).card =
      (choices number.properDivisors number).card * (choices number.divisors offset).card := by
  have divisibleMain : ∀ main ∈ choices number.properDivisors number,
      ∀ d ∈ main, modulus ∣ d := by
    intro main record divisor member
    obtain ⟨proper, total⟩ := mem_choices.mp record
    have zero := (exact_split divides gap (Nat.zero_le width)
      (proper.trans Nat.properDivisors_subset_divisors) (by simpa using total)).2
    by_contra missing
    have equality := sum_eq_zero_iff.mp zero divisor (mem_filter.mpr ⟨member, missing⟩)
    exact (Nat.pos_of_mem_properDivisors (proper member)).ne' equality
  have smallExtra : ∀ extra ∈ choices number.divisors offset,
      ∀ d ∈ extra, d ∈ number.properDivisors ∧ ¬modulus ∣ d := by
    intro extra record divisor member
    obtain ⟨allDivisors, total⟩ := mem_choices.mp record
    have below : divisor ≤ ∑ d ∈ extra, d := single_le_sum (fun d _ => Nat.zero_le d) member
    have small : divisor < modulus := by omega
    have dividesNumber := (Nat.mem_divisors.mp (allDivisors member)).1
    refine ⟨Nat.mem_properDivisors.mpr
      ⟨dividesNumber, small.trans_le (Nat.le_of_dvd positive divides)⟩, ?_⟩
    exact fun divisible =>
      small.not_ge (Nat.le_of_dvd (Nat.pos_of_mem_divisors (allDivisors member)) divisible)
  rw [← card_product]
  refine card_bij'
    (fun selected _ =>
      (selected.filter (fun d => modulus ∣ d), selected.filter (fun d => ¬modulus ∣ d)))
    (fun pair _ => pair.1 ∪ pair.2) ?_ ?_ ?_ ?_
  · intro selected record
    obtain ⟨proper, total⟩ := mem_choices.mp record
    have allDivisors := proper.trans Nat.properDivisors_subset_divisors
    obtain ⟨large, small⟩ := exact_split divides gap bounded allDivisors total
    exact mem_product.mpr ⟨mem_choices.mpr ⟨(filter_subset _ _).trans proper, large⟩,
      mem_choices.mpr ⟨(filter_subset _ _).trans allDivisors, small⟩⟩
  · rintro ⟨main, extra⟩ record
    obtain ⟨first, second⟩ := mem_product.mp record
    have apart : Disjoint main extra := disjoint_left.mpr fun d hd he =>
      (smallExtra extra second d he).2 (divisibleMain main first d hd)
    refine mem_choices.mpr ⟨union_subset (mem_choices.mp first).1
      (fun d hd => (smallExtra extra second d hd).1), ?_⟩
    exact (sum_union apart).trans (congrArg₂ (· + ·) (mem_choices.mp first).2
      (mem_choices.mp second).2)
  · intro selected _
    exact filter_union_filter_not_eq _ _
  · rintro ⟨main, extra⟩ record
    obtain ⟨first, second⟩ := mem_product.mp record
    have left := divisibleMain main first
    have right : ∀ d ∈ extra, ¬modulus ∣ d := fun d hd => (smallExtra extra second d hd).2
    apply Prod.ext
    · change filter _ (main ∪ extra) = main
      rw [filter_union, filter_true_of_mem left, filter_false_of_mem right, union_empty]
    · change filter _ (main ∪ extra) = extra
      have forbidden : ∀ d ∈ main, ¬¬modulus ∣ d := fun d hd denied => denied (left d hd)
      rw [filter_union, filter_false_of_mem forbidden, filter_true_of_mem right, empty_union]

#print axioms residue_witness
#print axioms obstruction
#print axioms family
#print axioms counterexample
#print axioms no_inclusion
#print axioms unbounded_counterexamples
#print axioms scale
#print axioms sharp_gap
#print axioms first_deficit
#print axioms semiperfect_multiple
#print axioms semiperfect
#print axioms no_negative_shift
#print axioms exact_split
#print axioms positive_shift
#print axioms representation_product

end Sidep.ShiftedDivisors
