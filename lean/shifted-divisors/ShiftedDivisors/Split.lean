module

public import ShiftedDivisors

/-!
At a split `n = u * v`, the multiples of `v` are scaled divisors of `u`.
The total left over controls an entire window of shifts. A weaker gap, with
no window term, suffices to descend representations of multiples of `v`.
-/

@[expose] public section

namespace Sidep.ShiftedDivisors

open Finset

theorem mem_scaled_divisors {u v d : ℕ} (positive : 0 < v) :
    d * v ∈ (u * v).divisors ↔ d ∈ u.divisors := by
  rw [Nat.mem_divisors, Nat.mem_divisors, mul_dvd_mul_iff_right positive.ne',
    mul_ne_zero_iff_right positive.ne']

theorem divisors_multiples {u v : ℕ} (positive : 0 < v) :
    {d ∈ (u * v).divisors | v ∣ d} = u.divisors.image (fun d => d * v) := by
  ext d
  constructor
  · intro member
    obtain ⟨belongs, divides⟩ := mem_filter.mp member
    obtain ⟨k, rfl⟩ := divides
    rw [Nat.mul_comm v k] at belongs ⊢
    exact mem_image.mpr ⟨k, (mem_scaled_divisors positive).mp belongs, rfl⟩
  · intro member
    obtain ⟨k, belongs, rfl⟩ := mem_image.mp member
    exact mem_filter.mpr ⟨(mem_scaled_divisors positive).mpr belongs, Nat.dvd_mul_left _ _⟩

private theorem sum_scaled {v : ℕ} (positive : 0 < v) (chosen : Finset ℕ) :
    (∑ d ∈ chosen.image (fun d => d * v), d) = (∑ d ∈ chosen, d) * v := by
  rw [sum_image (fun _ _ _ _ same => Nat.mul_right_cancel positive same), sum_mul]

/-- The partition identity does not require coprimality. -/
theorem sum_multiples_add_outsideSum (u v : ℕ) :
    (∑ d ∈ u.divisors, d) * v + outsideSum (u * v) v = ∑ d ∈ (u * v).divisors, d := by
  rcases Nat.eq_zero_or_pos v with rfl | positive
  · simp [outsideSum]
  rw [← sum_scaled positive, ← divisors_multiples positive, outsideSum]
  exact sum_filter_add_sum_filter_not _ _ _

theorem outsideSum_mul (u v : ℕ) :
    outsideSum (u * v) v = (∑ d ∈ (u * v).divisors, d) - v * ∑ d ∈ u.divisors, d := by
  rw [← sum_multiples_add_outsideSum, Nat.mul_comm v, Nat.add_sub_cancel_left]

/-- The paper's `T(u,v)`, including the end splits. -/
theorem outsideSum_coprime {u v : ℕ} (coprime : u.Coprime v) :
    outsideSum (u * v) v = (∑ d ∈ u.divisors, d) * ((∑ d ∈ v.divisors, d) - v) := by
  rw [outsideSum_mul, coprime.sum_divisors_mul, Nat.mul_comm v, Nat.mul_sub_left_distrib]

/-- All the conclusions for the same number and the same window. In particular
the modular obstruction applies to every subset, even one containing `number`. -/
structure ShiftConclusions (number width : ℕ) : Prop where
  modular : ∀ h : ℕ, 0 < h → h ≤ width → ∀ chosen : Finset ℕ, chosen ⊆ number.divisors →
    ¬ number ∣ h + ∑ d ∈ chosen, d
  below : ∀ h : ℕ, 0 < h → h ≤ width → ¬ representable number (number - h)
  above : ∀ h : ℕ, h ≤ width → (properSum number (number + h) ↔
    properSum number number ∧ representable number h)
  product : ∀ h : ℕ, h ≤ width → (choices number.properDivisors (number + h)).card =
    (choices number.properDivisors number).card * (choices number.divisors h).card

theorem simultaneous_shifts {number modulus width : ℕ}
    (positive : 0 < number) (divides : modulus ∣ number)
    (gap : width + outsideSum number modulus < modulus) :
    ShiftConclusions number width := by
  refine ⟨fun _ pos bound _ subset => no_negative_shift divides gap pos bound subset, ?_,
    fun _ bound => positive_shift positive divides gap bound,
    fun _ bound => representation_product positive divides gap bound⟩
  rintro h pos bound ⟨chosen, subset, total⟩
  have upper := Nat.le_of_dvd positive divides
  apply no_negative_shift divides gap pos bound subset
  rw [total, Nat.add_sub_of_le (by omega : h ≤ number)]

theorem simultaneous_shifts_coprime {u v width : ℕ}
    (positive : 0 < u) (coprime : u.Coprime v)
    (gap : width + (∑ d ∈ u.divisors, d) * ((∑ d ∈ v.divisors, d) - v) < v) :
    ShiftConclusions (u * v) width := by
  apply simultaneous_shifts (Nat.mul_pos positive (by omega)) (Nat.dvd_mul_left v u)
  rwa [outsideSum_coprime coprime]

theorem representable_scale {a target r : ℕ}
    (positive : 0 < r) (base : representable a target) :
    representable (a * r) (target * r) := by
  obtain ⟨chosen, subset, total⟩ := base
  refine ⟨chosen.image (fun d => d * r), ?_, by rw [sum_scaled positive, total]⟩
  intro d member
  obtain ⟨k, included, rfl⟩ := mem_image.mp member
  exact (mem_scaled_divisors positive).mpr (subset included)

/-- A multiple of `r` cannot have a nonzero contribution from the nonmultiples
if their *full* sum is less than `r`. There is no restriction on the target. -/
theorem only_multiples_of_gap {n r : ℕ} (gap : outsideSum n r < r)
    {chosen : Finset ℕ} (subset : chosen ⊆ n.divisors)
    (total : r ∣ ∑ d ∈ chosen, d) :
    ∀ d ∈ chosen, r ∣ d := by
  have inside : r ∣ ∑ d ∈ chosen with r ∣ d, d :=
    dvd_sum fun _ member => (mem_filter.mp member).2
  rw [← sum_filter_add_sum_filter_not chosen (fun d => r ∣ d) (fun d => d),
    ← Nat.dvd_add_iff_right inside] at total
  have bound : (∑ d ∈ chosen with ¬r ∣ d, d) ≤ outsideSum n r :=
    sum_le_sum_of_subset (filter_subset_filter _ subset)
  have zero := Nat.eq_zero_of_dvd_of_lt total (bound.trans_lt gap)
  intro d member
  by_contra missing
  exact (Nat.pos_of_mem_divisors (subset member)).ne'
    (sum_eq_zero_iff.mp zero d (mem_filter.mpr ⟨member, missing⟩))

/-- Recover an actual subset before scaling; this also preserves properness
when the original selection was proper. -/
theorem unscale {a r target : ℕ} (gap : outsideSum (a * r) r < r)
    {chosen : Finset ℕ} (subset : chosen ⊆ (a * r).divisors)
    (total : ∑ d ∈ chosen, d = target * r) :
    ∃ base : Finset ℕ, base.image (fun d => d * r) = chosen ∧
      base ⊆ a.divisors ∧ ∑ d ∈ base, d = target := by
  have positive : 0 < r := by omega
  have multiples := only_multiples_of_gap gap subset (by rw [total]; exact Nat.dvd_mul_left _ _)
  let base := chosen.image (fun d => d / r)
  have scaled : base.image (fun d => d * r) = chosen := by
    unfold base
    rw [image_image]
    refine (image_congr ?_).trans image_id
    exact fun ⦃d⦄ hd => Nat.div_mul_cancel (multiples d hd)
  refine ⟨base, scaled, ?_, Nat.mul_right_cancel positive ?_⟩
  · intro d member
    apply (mem_scaled_divisors positive).mp
    apply subset
    rw [← scaled]
    exact mem_image_of_mem _ member
  · rw [← sum_scaled positive, scaled, total]

theorem representable_scale_iff {a r target : ℕ} (gap : outsideSum (a * r) r < r) :
    representable (a * r) (target * r) ↔ representable a target := by
  constructor
  · rintro ⟨chosen, subset, total⟩
    obtain ⟨base, _, included, sum⟩ := unscale gap subset total
    exact ⟨base, included, sum⟩
  · exact representable_scale (by omega)

theorem properSum_scale_iff {a r target : ℕ} (gap : outsideSum (a * r) r < r) :
    properSum (a * r) (target * r) ↔ properSum a target := by
  have positive : 0 < r := by omega
  constructor
  · rintro ⟨chosen, subset, total⟩
    obtain ⟨base, scaled, included, sum⟩ :=
      unscale gap (subset.trans Nat.properDivisors_subset_divisors) total
    refine ⟨base, ?_, sum⟩
    intro d member
    have large : d * r ∈ chosen := by rw [← scaled]; exact mem_image_of_mem _ member
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors (included member),
      (Nat.mul_lt_mul_right positive).mp (Nat.mem_properDivisors.mp (subset large)).2⟩
  · intro base
    obtain ⟨chosen, subset, _, total⟩ := scale positive base
    exact ⟨chosen, subset, total⟩

theorem choices_card_pos {allowed : Finset ℕ} {target : ℕ} :
    0 < (choices allowed target).card ↔
      ∃ chosen : Finset ℕ, chosen ⊆ allowed ∧ ∑ d ∈ chosen, d = target := by
  simp [choices, Finset.Nonempty]

theorem choices_one {n : ℕ} (positive : 0 < n) :
    (choices n.divisors 1).card = 1 := by
  have unique : choices n.divisors 1 = {{1}} := by
    ext chosen
    rw [choices, mem_filter, mem_powerset, mem_singleton]
    constructor
    · rintro ⟨subset, total⟩
      have small : chosen ⊆ ({1} : Finset ℕ) := by
        intro d member
        have pos := Nat.pos_of_mem_divisors (subset member)
        have upper : d ≤ ∑ d ∈ chosen, d := single_le_sum (fun d _ => Nat.zero_le d) member
        exact mem_singleton.mpr (by omega)
      have nonempty : chosen.Nonempty := by
        apply nonempty_iff_ne_empty.mpr
        rintro rfl
        simp at total
      exact eq_of_subset_of_card_le small (by simpa using nonempty)
    · rintro rfl
      simp [positive.ne']
  rw [unique, card_singleton]

theorem ShiftConclusions.one {n width : ℕ} (window : ShiftConclusions n width)
    (positive : 0 < n) (wide : 1 ≤ width) :
    ¬ representable n (n - 1) ∧
      (choices n.properDivisors (n + 1)).card = (choices n.properDivisors n).card := by
  refine ⟨window.below 1 Nat.one_pos wide, ?_⟩
  rw [window.product 1 wide, choices_one positive, Nat.mul_one]

/-- Among positive divisors at most two, only `1` is available. -/
theorem odd_misses_two {a : ℕ} (odd : Odd a) : ¬ representable a 2 := by
  rintro ⟨chosen, subset, total⟩
  have small : chosen ⊆ ({1} : Finset ℕ) := by
    intro d member
    have positive := Nat.pos_of_mem_divisors (subset member)
    have upper : d ≤ ∑ d ∈ chosen, d := single_le_sum (fun d _ => Nat.zero_le d) member
    have different : d ≠ 2 := by
      rintro rfl
      exact odd.not_two_dvd_nat (Nat.dvd_of_mem_divisors (subset member))
    exact mem_singleton.mpr (by omega)
  have upper : (∑ d ∈ chosen, d) ≤ ∑ d ∈ ({1} : Finset ℕ), d :=
    sum_le_sum_of_subset small
  simp [total] at upper

/-- If `h` is missing, a representation of `a + h` cannot contain `a`. -/
theorem properSum_of_missing_shift {a h : ℕ} (hit : representable a (a + h))
    (miss : ¬ representable a h) : properSum a (a + h) := by
  obtain ⟨chosen, subset, total⟩ := hit
  have absent : a ∉ chosen := by
    intro member
    have split := (add_sum_erase chosen (fun d => d) member).trans total
    exact miss ⟨chosen.erase a, (erase_subset _ _).trans subset, Nat.add_left_cancel split⟩
  refine ⟨chosen, ?_, total⟩
  intro d member
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors (subset member),
    lt_of_le_of_ne (Nat.divisor_le (subset member)) (fun eq => absent (eq ▸ member))⟩

theorem scaled_missing_shift {a r h : ℕ} (gap : outsideSum (a * r) r < r)
    (hit : representable a (a + h)) (miss : ¬ representable a h) :
    properSum (a * r) (a * r + h * r) ∧ ¬ representable (a * r) (h * r) := by
  rw [← Nat.add_mul, properSum_scale_iff gap, representable_scale_iff gap]
  exact ⟨properSum_of_missing_shift hit miss, miss⟩

/-- The deterministic sharpness mechanism of Theorem 6. The gap is just
`T(a,r) < r`; it need not separate the window containing `2*r`. -/
theorem positive_shift_counterexample {a r : ℕ}
    (odd : Odd a) (coprime : a.Coprime r)
    (gap : (∑ d ∈ a.divisors, d) * ((∑ d ∈ r.divisors, d) - r) < r)
    (hit : representable a (a + 2)) :
    0 < (choices (a * r).properDivisors (a * r + 2 * r)).card ∧
      (choices (a * r).divisors (2 * r)).card = 0 := by
  rw [← outsideSum_coprime coprime] at gap
  obtain ⟨proper, missing⟩ := scaled_missing_shift gap hit (odd_misses_two odd)
  exact ⟨choices_card_pos.mpr proper,
    Nat.eq_zero_of_not_pos (fun pos => missing (choices_card_pos.mp pos))⟩

/-- Abundance persists on scaling, including when the factors are not coprime. -/
theorem oddAbundant.mul_odd {a r : ℕ} (base : oddAbundant a) (odd : Odd r) :
    oddAbundant (a * r) := by
  have positive : 0 < r := by obtain ⟨k, hk⟩ := odd; omega
  refine ⟨Nat.odd_mul.mpr ⟨base.1, odd⟩, ?_⟩
  rw [← sum_multiples_add_outsideSum, ← Nat.mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right base.2 positive).trans_le (Nat.le_add_right _ _)

/-- A family with an explicit seed, requiring no coverage or counting result.
For the sum `947`, omit `1` and `27` from the proper divisors of `945`. -/
theorem positive_shift_family {p : ℕ} (prime : p.Prime) (large : 1920 < p) :
    oddAbundant (945 * p) ∧
    0 < (choices (945 * p).properDivisors (945 * p + 2 * p)).card ∧
      (choices (945 * p).divisors (2 * p)).card = 0 := by
  have base : oddAbundant 945 := ⟨by decide, by rw [sigma945]; decide⟩
  have coprime : Nat.Coprime 945 p := by
    rw [Nat.coprime_comm, prime.coprime_iff_not_dvd]
    intro divides
    have := Nat.le_of_dvd (by decide : 0 < 945) divides
    omega
  refine ⟨base.mul_odd (prime.odd_of_ne_two (by omega)),
    positive_shift_counterexample base.1 coprime ?_ ?_⟩
  · rw [sigma945, prime.divisors, sum_pair (by omega : 1 ≠ p), Nat.add_sub_cancel]
    simpa using large
  · let chosen : Finset ℕ := {3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 135, 189, 315}
    have bounds : ∀ d ∈ chosen, d ∣ 945 := by unfold chosen; decide +kernel
    exact ⟨chosen, fun _ hd => Nat.mem_divisors.mpr ⟨bounds _ hd, by decide⟩,
      by unfold chosen; decide +kernel⟩

namespace Split

/-! ## The finite counting reductions

The predicates are on integers, not on choices of shift, subset or split.
Counting a filtered interval therefore counts each integer just once.
-/

def below (width n : ℕ) : Prop :=
  ∃ h : ℕ, 0 < h ∧ h ≤ min width n ∧ representable n (n - h)

def oddBelow (width n : ℕ) : Prop :=
  oddAbundant n ∧ below width n

def modular (width n : ℕ) : Prop :=
  ∃ h : ℕ, 0 < h ∧ h ≤ width ∧ ∃ chosen : Finset ℕ,
    chosen ⊆ n.divisors ∧ n ∣ h + ∑ d ∈ chosen, d

def productFailure (width n : ℕ) : Prop :=
  ∃ h ≤ width, (choices n.properDivisors (n + h)).card ≠
    (choices n.properDivisors n).card * (choices n.divisors h).card

def sharp (width n : ℕ) : Prop :=
  oddAbundant n ∧ ∃ h ≤ width, 0 < (choices n.properDivisors (n + h)).card ∧
    (choices n.divisors h).card = 0

/-- All primes on the left precede all primes on the right. In particular
no prime power is split between the factors. Either factor may be `1`. -/
def ordered (u v : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ u → ∀ q : ℕ, q.Prime → q ∣ v → p < q

theorem ordered.coprime {u v : ℕ} (order : ordered u v) : u.Coprime v :=
  Nat.coprime_of_dvd fun p prime left right =>
    (lt_irrefl p) (order p prime left p prime right)

theorem ordered_iff_cutoff {u v : ℕ} (positive : 0 < u) :
    ordered u v ↔ ∃ cutoff : ℕ, (∀ p : ℕ, p.Prime → p ∣ u → p < cutoff) ∧
      (∀ q : ℕ, q.Prime → q ∣ v → cutoff ≤ q) := by
  constructor
  · intro order
    by_cases unit : v = 1
    · subst v
      exact ⟨u + 1, fun _ _ divides => Nat.lt_succ_of_le (Nat.le_of_dvd positive divides),
        fun _ prime divides => (prime.ne_one (Nat.dvd_one.mp divides)).elim⟩
    · exact ⟨v.minFac, fun p prime divides =>
        order p prime divides _ (Nat.minFac_prime unit) (Nat.minFac_dvd v),
        fun _ prime divides => Nat.minFac_le_of_dvd prime.two_le divides⟩
  · rintro ⟨_, small, large⟩ p hp left q hq right
    exact (small p hp left).trans_le (large q hq right)

/-- The predicate counted by `E(X,H)` for the ordered splits of the paper. -/
def nonseparating (width n : ℕ) : Prop :=
  ∀ u v : ℕ, n = u * v → ordered u v →
    v ≤ width + (∑ d ∈ u.divisors, d) * ((∑ d ∈ v.divisors, d) - v)

/-- A stronger obstruction, testing every divisor as a possible modulus. -/
def noGap (width n : ℕ) : Prop :=
  ∀ v : ℕ, v ∣ n → v ≤ width + outsideSum n v

theorem noGap.nonseparating {width n : ℕ} (all : noGap width n) :
    nonseparating width n := by
  rintro u v rfl order
  rw [← outsideSum_coprime order.coprime]
  exact all v (Nat.dvd_mul_left v u)

theorem below.modular {width n : ℕ} (witness : below width n) : modular width n := by
  obtain ⟨h, positive, bound, chosen, subset, total⟩ := witness
  obtain ⟨window, fits⟩ := le_min_iff.mp bound
  refine ⟨h, positive, window, chosen, subset, ?_⟩
  rw [total, Nat.add_sub_of_le fits]

theorem modular.noGap {width n : ℕ} (witness : modular width n) : noGap width n := by
  obtain ⟨h, positive, bound, chosen, subset, congruence⟩ := witness
  intro v divides
  exact le_of_not_gt fun gap => no_negative_shift divides gap positive bound subset congruence

theorem sharp.productFailure {width n : ℕ} (witness : sharp width n) :
    productFailure width n := by
  obtain ⟨_, h, bound, positive, zero⟩ := witness
  refine ⟨h, bound, ?_⟩
  rw [zero, Nat.mul_zero]
  exact positive.ne'

theorem productFailure.noGap {width n : ℕ} (failure : productFailure width n)
    (positive : 0 < n) : noGap width n := by
  obtain ⟨h, bound, different⟩ := failure
  intro v divides
  exact le_of_not_gt fun gap => different (representation_product positive divides gap bound)

noncomputable def upTo (X : ℕ) (property : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Ioc 0 X).filter property

@[simp] theorem mem_upTo {X n : ℕ} {property : ℕ → Prop} :
    n ∈ upTo X property ↔ 0 < n ∧ n ≤ X ∧ property n := by
  simp [upTo, and_assoc]

theorem upTo_subset {X : ℕ} {first second : ℕ → Prop}
    (step : ∀ n, 0 < n → n ≤ X → first n → second n) :
    upTo X first ⊆ upTo X second := by
  intro n member
  obtain ⟨positive, bound, witness⟩ := mem_upTo.mp member
  exact mem_upTo.mpr ⟨positive, bound, step n positive bound witness⟩

noncomputable def count (X : ℕ) (property : ℕ → Prop) : ℕ :=
  (upTo X property).card

theorem count_le {X : ℕ} {first second : ℕ → Prop}
    (step : ∀ n, 0 < n → n ≤ X → first n → second n) :
    count X first ≤ count X second :=
  card_le_card (upTo_subset step)

theorem count_le_limit (X : ℕ) (property : ℕ → Prop) : count X property ≤ X := by
  have subset : upTo X property ⊆ Ioc 0 X := by
    intro n member
    obtain ⟨positive, bound, _⟩ := mem_upTo.mp member
    exact mem_Ioc.mpr ⟨positive, bound⟩
  simpa [count] using card_le_card subset

theorem simultaneous_count (X H : ℕ) :
    count X (fun n => ¬ ShiftConclusions n H) ≤ count X (nonseparating H) := by
  apply count_le
  intro n positive _ failure
  apply noGap.nonseparating
  intro v divides
  exact le_of_not_gt fun gap => failure (simultaneous_shifts positive divides gap)

/-- A single exceptional set suffices for both sides of the target. -/
theorem bad_union_subset (X H : ℕ) :
    upTo X (modular H) ∪ upTo X (productFailure H) ⊆ upTo X (nonseparating H) :=
  union_subset (upTo_subset fun _ _ _ witness => witness.noGap.nonseparating)
    (upTo_subset fun _ pos _ failure => (failure.noGap pos).nonseparating)

/-- `N_odd ≤ N ≤ B ≤ E`, with the exact interval of allowed negative shifts. -/
theorem window_counts (X H : ℕ) :
    count X (oddBelow H) ≤ count X (below H) ∧
    count X (below H) ≤ count X (modular H) ∧
    count X (modular H) ≤ count X (nonseparating H) :=
  ⟨count_le fun _ _ _ witness => witness.2,
   count_le fun _ _ _ witness => witness.modular,
   count_le fun _ _ _ witness => witness.noGap.nonseparating⟩

theorem exception_counts (X H : ℕ) :
    count X (sharp H) ≤ count X (productFailure H) ∧
    count X (productFailure H) ≤ count X (nonseparating H) :=
  ⟨count_le fun _ _ _ witness => witness.productFailure,
   count_le fun _ pos _ failure => (failure.noGap pos).nonseparating⟩

/-- The finite data used from the lower construction. The interval of subset
sums is a property of the first factor alone. -/
structure CoveredPair (a r : ℕ) : Prop where
  large : 4 ≤ a
  abundant : oddAbundant a
  coverage : ∀ s : ℕ, 3 ≤ s → s ≤ (∑ d ∈ a.divisors, d) - 3 → representable a s
  odd : Odd r
  coprime : a.Coprime r
  gap : (∑ d ∈ a.divisors, d) * ((∑ d ∈ r.divisors, d) - r) < r

def coveredProducts (width n : ℕ) : Prop :=
  ∃ a r : ℕ, n = a * r ∧ r ≤ width ∧ CoveredPair a r

theorem CoveredPair.oddBelow {a r H : ℕ} (pair : CoveredPair a r) (bound : r ≤ H) :
    oddBelow H (a * r) := by
  have large := pair.large
  have abundant := pair.abundant.2
  have positive := lt_of_le_of_lt (Nat.zero_le _) pair.gap
  have hit := pair.coverage (a - 1) (by omega) (by omega)
  refine ⟨pair.abundant.mul_odd pair.odd, r, positive,
    le_min bound (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
  simpa only [Nat.sub_mul, Nat.one_mul] using representable_scale positive hit

theorem CoveredPair.sharp {a r H : ℕ} (pair : CoveredPair a r) (bound : r ≤ H / 2) :
    sharp H (a * r) := by
  have large := pair.large
  have abundant := pair.abundant.2
  have hit := pair.coverage (a + 2) (by omega) (by omega)
  exact ⟨pair.abundant.mul_odd pair.odd, 2 * r, by omega,
    positive_shift_counterexample pair.abundant.1 pair.coprime pair.gap hit⟩

/-- Lower bounds count distinct products, without assuming that factorizations
are unique. The positive shift is `2*r`, hence the halved width. -/
theorem lower_counts (X H : ℕ) :
    count X (coveredProducts H) ≤ count X (oddBelow H) ∧
    count X (coveredProducts (H / 2)) ≤ count X (sharp H) := by
  constructor
  · apply count_le
    rintro _ _ _ ⟨a, r, rfl, bound, pair⟩
    exact pair.oddBelow bound
  · apply count_le
    rintro _ _ _ ⟨a, r, rfl, bound, pair⟩
    exact pair.sharp bound

/-! ## Finite reductions for the fixed-shift corollary -/

/-- Multiples of positive semiperfect integers at most `Y`. -/
def smallSemiperfect (Y n : ℕ) : Prop :=
  ∃ u : ℕ, 0 < u ∧ u ≤ Y ∧ u ∣ n ∧ properSum u u

theorem smallSemiperfect.semiperfect {n Y : ℕ}
    (witness : smallSemiperfect Y n) (positive : 0 < n) : properSum n n := by
  obtain ⟨u, _, _, ⟨v, rfl⟩, seed⟩ := witness
  have large := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left v u) positive
  obtain ⟨chosen, subset, _, total⟩ := scale large seed
  exact ⟨chosen, subset, total⟩

/-- For natural cutoffs `X,Y`, testing the integral width `X / Y` suffices:
`X / Y < v` implies `u < Y` whenever `u*v ≤ X`. -/
theorem smallSemiperfect_of_gap {n X Y v : ℕ}
    (positive : 0 < n) (bound : n ≤ X) (cutoff : 0 < Y)
    (divides : v ∣ n) (gap : X / Y + outsideSum n v < v)
    (main : properSum n n) : smallSemiperfect Y n := by
  obtain ⟨u, rfl⟩ := divides
  rw [Nat.mul_comm v u] at positive bound gap main ⊢
  have edge := (Nat.div_lt_iff_lt_mul cutoff).mp ((Nat.le_add_right _ _).trans_lt gap)
  rw [Nat.mul_comm v Y] at edge
  have rest : outsideSum (u * v) v < v := (Nat.le_add_left _ _).trans_lt gap
  have large := Nat.lt_of_le_of_lt (Nat.zero_le _) rest
  have small := (Nat.mul_lt_mul_right large).mp (bound.trans_lt edge)
  exact ⟨u, Nat.pos_of_dvd_of_pos (Nat.dvd_mul_right u v) positive, small.le,
    Nat.dvd_mul_right u v, (properSum_scale_iff rest).mp main⟩

theorem semiperfect_tail_count (X : ℕ) {Y : ℕ} (cutoff : 0 < Y) :
    count X (fun n => properSum n n ∧ ¬ smallSemiperfect Y n) ≤
      count X (nonseparating (X / Y)) := by
  apply count_le
  rintro n positive bound ⟨main, missing⟩
  apply noGap.nonseparating
  intro v divides
  exact le_of_not_gt fun gap =>
    missing (smallSemiperfect_of_gap positive bound cutoff divides gap main)

def above (h n : ℕ) : Prop := properSum n (n + h)

theorem above_iff_count_pos {h n : ℕ} :
    above h n ↔ 0 < (choices n.properDivisors (n + h)).card :=
  choices_card_pos.symm

def cutoffModel (Y h n : ℕ) : Prop :=
  smallSemiperfect Y n ∧ representable n h

private theorem transfer_representation {n m h : ℕ} (positive : 0 < m)
    (transfer : ∀ d : ℕ, 0 < d → d ≤ h → d ∣ n → d ∣ m)
    (hit : representable n h) : representable m h := by
  obtain ⟨chosen, subset, total⟩ := hit
  refine ⟨chosen, ?_, total⟩
  intro d member
  have upper : d ≤ ∑ d ∈ chosen, d := single_le_sum (fun d _ => Nat.zero_le d) member
  have old := subset member
  exact Nat.mem_divisors.mpr ⟨transfer d (Nat.pos_of_mem_divisors old)
    (upper.trans_eq total) (Nat.dvd_of_mem_divisors old), positive.ne'⟩

theorem representable_period {n t h : ℕ} (positive : 0 < n)
    (period : ∀ d : ℕ, 0 < d → d ≤ h → d ∣ t) :
    representable (n + t) h ↔ representable n h :=
  ⟨transfer_representation positive fun d pos le => (Nat.dvd_add_iff_left (period d pos le)).mpr,
   transfer_representation (Nat.add_pos_left positive _) fun d pos le =>
     (Nat.dvd_add_iff_left (period d pos le)).mp⟩

/-- Both tests repeat with a common period. Only positive `n` are tested
because `Nat.divisors 0` is empty. -/
theorem cutoffModel_periodic (Y h n : ℕ) (positive : 0 < n) :
    cutoffModel Y h (n + (max Y h).factorial) ↔ cutoffModel Y h n := by
  apply and_congr
  · have period (d : ℕ) (pos : 0 < d) (le : d ≤ Y) :
        d ∣ n ↔ d ∣ n + (max Y h).factorial :=
      Nat.dvd_add_iff_left (Nat.dvd_factorial pos (le.trans (le_max_left _ _)))
    constructor
    · rintro ⟨d, pos, le, divides, seed⟩
      exact ⟨d, pos, le, (period d pos le).mpr divides, seed⟩
    · rintro ⟨d, pos, le, divides, seed⟩
      exact ⟨d, pos, le, (period d pos le).mp divides, seed⟩
  · exact representable_period positive fun _ pos le =>
      Nat.dvd_factorial pos (le.trans (le_max_right _ _))

/-- One separating split simultaneously identifies the proper representation
test and descends its semiperfect part to the finite cutoff. -/
theorem cutoffModel_error (X h : ℕ) {Y : ℕ} (cutoff : 0 < Y) :
    upTo X (fun n => ¬ (above h n ↔ cutoffModel Y h n)) ⊆
      upTo X (nonseparating (max h (X / Y))) := by
  apply upTo_subset
  intro n positive bound different
  apply noGap.nonseparating
  intro v divides
  apply le_of_not_gt
  intro gap
  have split := positive_shift positive divides gap (le_max_left _ _)
  have main : properSum n n ↔ smallSemiperfect Y n :=
    ⟨smallSemiperfect_of_gap positive bound cutoff divides
      ((Nat.add_le_add_right (le_max_right _ _) _).trans_lt gap),
      fun small => small.semiperfect positive⟩
  exact different (split.trans (and_congr main Iff.rfl))

private theorem count_add_period {property : ℕ → Prop} {period : ℕ}
    (periodic : ∀ n, 0 < n → (property (n + period) ↔ property n)) (X : ℕ) :
    count (X + period) property = count X property + count period property := by
  have partition : upTo (X + period) property =
      (upTo X property).image (fun n => n + period) ∪ upTo period property := by
    ext n
    rw [mem_upTo, mem_union, mem_image, mem_upTo]
    constructor
    · rintro ⟨positive, bound, test⟩
      by_cases small : n ≤ period
      · exact Or.inr ⟨positive, small, test⟩
      · have pos : 0 < n - period := by omega
        have eq : n - period + period = n := by omega
        have same := periodic (n - period) pos
        rw [eq] at same
        exact Or.inl ⟨n - period, mem_upTo.mpr ⟨pos, by omega, same.mp test⟩, eq⟩
    · rintro (⟨k, member, rfl⟩ | ⟨pos, bound, test⟩)
      · obtain ⟨pos, le, test⟩ := mem_upTo.mp member
        exact ⟨by omega, by omega, (periodic k pos).mpr test⟩
      · exact ⟨pos, by omega, test⟩
  have apart : Disjoint ((upTo X property).image (fun n => n + period))
      (upTo period property) := by
    apply disjoint_left.mpr
    intro n left right
    obtain ⟨k, member, rfl⟩ := mem_image.mp left
    have pos := (mem_upTo.mp member).1
    have le := (mem_upTo.mp right).2.1
    omega
  unfold count
  rw [partition, card_union_of_disjoint apart,
    card_image_of_injective _ (fun _ _ same => Nat.add_right_cancel same)]

/-- An exact quotient-and-remainder count for any periodic test on positive
integers. Apply with `cutoffModel_periodic Y h` for the finite approximation. -/
theorem count_periodic {property : ℕ → Prop} {period : ℕ}
    (periodic : ∀ n, 0 < n → (property (n + period) ↔ property n)) (X : ℕ) :
    count X property = X / period * count period property + count (X % period) property := by
  have blocks (k : ℕ) : count (X % period + period * k) property =
      k * count period property + count (X % period) property := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, count_add_period periodic, ih, Nat.succ_mul]
      omega
  simpa only [Nat.mod_add_div] using blocks (X / period)

private theorem count_le_of_error {X : ℕ} {first second errors : ℕ → Prop}
    (difference : upTo X (fun n => ¬ (first n ↔ second n)) ⊆ upTo X errors) :
    count X first ≤ count X second + count X errors := by
  have inclusion : upTo X first ⊆ upTo X second ∪ upTo X errors := by
    intro n member
    obtain ⟨positive, bound, left⟩ := mem_upTo.mp member
    by_cases right : second n
    · exact mem_union.mpr (Or.inl (mem_upTo.mpr ⟨positive, bound, right⟩))
    · exact mem_union.mpr (Or.inr (difference
        (mem_upTo.mpr ⟨positive, bound, fun same => right (same.mp left)⟩)))
  exact (card_le_card inclusion).trans (card_union_le _ _)

/-- The actual count is estimated by complete periods. The two errors are
the final incomplete period and one count of nonseparating integers. -/
theorem cutoffModel_bounds (X h : ℕ) {Y : ℕ} (cutoff : 0 < Y) :
    let period := (max Y h).factorial
    let blocks := X / period * count period (cutoffModel Y h)
    let errors := count X (nonseparating (max h (X / Y)))
    blocks ≤ count X (above h) + errors ∧
      count X (above h) ≤ blocks + X % period + errors := by
  have error := cutoffModel_error X h cutoff
  have upper := count_le_of_error error
  have lower : count X (cutoffModel Y h) ≤
      count X (above h) + count X (nonseparating (max h (X / Y))) := by
    apply count_le_of_error
    refine (upTo_subset ?_).trans error
    exact fun _ _ _ different same => different same.symm
  rw [count_periodic (cutoffModel_periodic Y h) X] at upper lower
  exact ⟨(Nat.le_add_right _ _).trans lower,
    upper.trans (Nat.add_le_add (Nat.add_le_add le_rfl (count_le_limit _ _)) le_rfl)⟩

/-- For the lower bound on density we can exhibit the proper sum directly.
If `n = 6*r > 6*h`, the extra divisor `h` (when nonzero) is smaller than
every summand of the scaled representation `r + 2*r + 3*r`. -/
theorem above_of_common_multiple {n h : ℕ} (six : 6 ∣ n) (offset : h = 0 ∨ h ∣ n)
    (large : 6 * h < n) : above h n := by
  obtain ⟨r, rfl⟩ := six
  have small := (Nat.mul_lt_mul_left (by decide : 0 < 6)).mp large
  have seed : properSum 6 6 := by
    refine ⟨{1, 2, 3}, ?_, ?_⟩ <;> decide +kernel
  obtain ⟨chosen, subset, multiples, total⟩ := scale (by omega : 0 < r) seed
  rcases offset with rfl | divides
  · exact ⟨chosen, subset, total⟩
  · have positive := Nat.pos_of_dvd_of_pos divides (by omega)
    have absent : h ∉ chosen := fun member =>
      small.not_ge (Nat.le_of_dvd positive (multiples h member))
    have proper := Nat.mem_properDivisors.mpr ⟨divides, by omega⟩
    refine ⟨insert h chosen, insert_subset proper subset, ?_⟩
    rw [sum_insert absent, total, Nat.add_comm]

theorem common_multiple_count {m h : ℕ} (X : ℕ) (positive : 0 < m)
    (six : 6 ∣ m) (offset : h = 0 ∨ h ∣ m) :
    X / m - (6 * h) / m ≤ count X (above h) := by
  have inclusion : (Ioc (6 * h / m) (X / m)).image (fun k => k * m) ⊆ upTo X (above h) := by
    intro n member
    obtain ⟨k, index, rfl⟩ := mem_image.mp member
    obtain ⟨lower, upper⟩ := mem_Ioc.mp index
    have large := (Nat.div_lt_iff_lt_mul positive).mp lower
    have divides := Nat.dvd_mul_left m k
    exact mem_upTo.mpr ⟨(Nat.zero_le _).trans_lt large, (Nat.le_div_iff_mul_le positive).mp upper,
      above_of_common_multiple (six.trans divides) (offset.imp_right (·.trans divides)) large⟩
  have bound := card_le_card inclusion
  rw [card_image_of_injective _ (fun _ _ same => Nat.mul_right_cancel positive same),
    Nat.card_Ioc] at bound
  exact bound

theorem fixed_shift_lower_count (X : ℕ) {h : ℕ} (positive : 0 < h) :
    X / Nat.lcm 6 h - (6 * h) / Nat.lcm 6 h ≤ count X (above h) :=
  common_multiple_count X (Nat.lcm_pos (by decide) positive) (Nat.dvd_lcm_left _ _)
    (Or.inr (Nat.dvd_lcm_right _ _))

theorem zero_shift_lower_count (X : ℕ) : X / 6 ≤ count X (above 0) := by
  simpa using common_multiple_count (m := 6) (h := 0) X (by decide) dvd_rfl (Or.inl rfl)

end Split

#print axioms outsideSum_mul
#print axioms outsideSum_coprime
#print axioms simultaneous_shifts
#print axioms simultaneous_shifts_coprime
#print axioms unscale
#print axioms representable_scale_iff
#print axioms properSum_scale_iff
#print axioms ShiftConclusions.one
#print axioms scaled_missing_shift
#print axioms positive_shift_counterexample
#print axioms positive_shift_family
#print axioms Split.ordered_iff_cutoff
#print axioms Split.simultaneous_count
#print axioms Split.bad_union_subset
#print axioms Split.window_counts
#print axioms Split.exception_counts
#print axioms Split.lower_counts
#print axioms Split.semiperfect_tail_count
#print axioms Split.cutoffModel_periodic
#print axioms Split.cutoffModel_error
#print axioms Split.count_periodic
#print axioms Split.cutoffModel_bounds
#print axioms Split.fixed_shift_lower_count
#print axioms Split.zero_shift_lower_count

end Sidep.ShiftedDivisors
