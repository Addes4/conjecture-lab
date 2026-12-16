module

public import PrimeBalance
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Eliminating an arbitrary prime

For each prime `q`, the positive integers supported on primes at least `q`
split uniquely as `q ^ k * m`, where every prime factor of `m` exceeds `q`.
The cases `k > 0` and `k = 0` have different balance equations. We count both
at a natural cutoff, using cross-products even when the formal exponent is
negative.
-/

@[expose] public section

namespace Sidep.PrimeBalance

open Finset

/-- A positive integer with all prime factors strictly above `q`. This includes `1`. -/
def rough (q m : ℕ) : Prop :=
  0 < m ∧ ∀ p ∈ m.primeFactors, q < p

/-- Exact comparison `q ^ e * m ≤ limit` for a signed exponent. -/
def primeUnder (q limit m : ℕ) (e : ℤ) : Prop :=
  q ^ e.toNat * m ≤ limit * q ^ (-e).toNat

/-- We use this lift to count solutions only when the formal exponent is positive. -/
def primeLift (q m : ℕ) : ℕ :=
  q ^ ((q : ℤ) - 1 + balance m).toNat * m

variable {q m n k limit : ℕ}

theorem rough.not_dvd (hm : rough q m) (hq : q.Prime) : ¬ q ∣ m :=
  fun hd => (lt_irrefl q) (hm.2 q (hq.mem_primeFactors hd hm.1.ne'))

theorem rough_of_not_dvd (hn : 0 < n) (support : ∀ p ∈ n.primeFactors, q ≤ p)
    (absent : ¬ q ∣ n) : rough q n := by
  refine ⟨hn, fun p hp => lt_of_le_of_ne (support p hp) ?_⟩
  rintro rfl
  exact absent (Nat.dvd_of_mem_primeFactors hp)

/-- `ordCompl[q] n` is `n / q ^ n.factorization q`, the canonical remaining part. -/
theorem prime_decomposition (hq : q.Prime) (hn : 0 < n)
    (support : ∀ p ∈ n.primeFactors, q ≤ p) :
    rough q (ordCompl[q] n) ∧ q ^ n.factorization q * ordCompl[q] n = n := by
  refine ⟨?_, Nat.ordProj_mul_ordCompl_eq_self n q⟩
  apply rough_of_not_dvd (Nat.ordCompl_pos q hn.ne') _ (Nat.not_dvd_ordCompl hq hn.ne')
  intro p hp
  exact support p (Nat.primeFactors_mono (Nat.ordCompl_dvd n q) hn.ne' hp)

theorem prime_exponent (hq : q.Prime) (hm : rough q m) (k : ℕ) :
    (q ^ k * m).factorization q = k := by
  rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hm.1.ne', Finsupp.add_apply,
    Nat.factorization_pow_self hq, Nat.factorization_eq_zero_of_not_dvd (hm.not_dvd hq),
    add_zero]

theorem prime_other_exponent (hq : q.Prime) (hm : rough q m) (k : ℕ)
    {p : ℕ} (different : p ≠ q) :
    (q ^ k * m).factorization p = m.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hm.1.ne', hq.factorization_pow,
    Finsupp.add_apply, Finsupp.single_eq_of_ne different, zero_add]

theorem prime_recovery (hq : q.Prime) (hm : rough q m) (k : ℕ) :
    ordCompl[q] (q ^ k * m) = m :=
  Nat.ordCompl_pow_mul_of_not_dvd k hq (hm.not_dvd hq)

theorem prime_pow_mul_inj (hq : q.Prime) (hm : rough q m) (hn : rough q n) {j : ℕ} :
    q ^ k * m = q ^ j * n ↔ k = j ∧ m = n := by
  constructor
  · intro same
    have powers := congrArg (fun a : ℕ => a.factorization q) same
    have parts := congrArg (fun a : ℕ => ordCompl[q] a) same
    rw [prime_exponent hq hm, prime_exponent hq hn] at powers
    rw [prime_recovery hq hm, prime_recovery hq hn] at parts
    exact ⟨powers, parts⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem primeLift_injective (hq : q.Prime) (hm : rough q m) (hn : rough q n)
    (same : primeLift q m = primeLift q n) : m = n :=
  ((prime_pow_mul_inj hq hm hn).mp same).2

theorem prime_support (hq : q.Prime) (hm : rough q m) (positive : 0 < k) :
    (q ^ k * m).primeFactors = insert q m.primeFactors := by
  rw [Nat.primeFactors_mul (pow_ne_zero _ hq.ne_zero) hm.1.ne',
    Nat.primeFactors_prime_pow positive.ne' hq, singleton_union]

theorem prime_bigOmega (hq : q.Prime) (hm : rough q m) (positive : 0 < k) :
    bigOmega (q ^ k * m) = k + bigOmega m := by
  have fresh : q ∉ m.primeFactors := fun h => (lt_irrefl q) (hm.2 q h)
  unfold bigOmega
  rw [prime_support hq hm positive, sum_insert fresh, prime_exponent hq hm]
  exact congrArg (k + ·) (sum_congr rfl fun p hp =>
    prime_other_exponent hq hm k (hm.2 p hp).ne')

theorem prime_balance (hq : q.Prime) (hm : rough q m) (positive : 0 < k) :
    balance (q ^ k * m) = (q : ℤ) - 1 + balance m - k := by
  have fresh : q ∉ m.primeFactors := fun h => (lt_irrefl q) (hm.2 q h)
  unfold balance primeSum
  rw [prime_support hq hm positive, sum_insert fresh, card_insert_of_notMem fresh,
    prime_bigOmega hq hm positive]
  omega

theorem prime_exponent_iff (hq : q.Prime) (hm : rough q m) (positive : 0 < k) :
    member (q ^ k * m) ↔ (k : ℤ) = (q : ℤ) - 1 + balance m := by
  rw [membership, prime_balance hq hm positive, and_iff_right (Nat.mul_pos
    (Nat.pow_pos hq.pos) hm.1), sub_eq_zero, eq_comm]

theorem prime_criterion (hq : q.Prime) (hm : rough q m) (positive : 0 < k) :
    member (q ^ k * m) ↔
      2 - (q : ℤ) ≤ balance m ∧ k = ((q : ℤ) - 1 + balance m).toNat := by
  rw [prime_exponent_iff hq hm positive]
  omega

/-- An absent prime contributes neither to the support nor to the multiplicity. -/
theorem prime_criterion_all (hq : q.Prime) (hm : rough q m) (k : ℕ) :
    member (q ^ k * m) ↔
      (k = 0 ∧ balance m = 0) ∨ (0 < k ∧ (k : ℤ) = (q : ℤ) - 1 + balance m) := by
  rcases Nat.eq_zero_or_pos k with rfl | positive
  · simp [membership, hm.1]
  · simp [prime_exponent_iff hq hm positive, positive, positive.ne']

theorem primeLift_spec (hq : q.Prime) (hm : rough q m) (threshold : 2 - (q : ℤ) ≤ balance m) :
    member (primeLift q m) ∧ (∀ p ∈ (primeLift q m).primeFactors, q ≤ p) ∧ q ∣ primeLift q m := by
  have positive : 0 < ((q : ℤ) - 1 + balance m).toNat := by omega
  unfold primeLift
  refine ⟨(prime_criterion hq hm positive).mpr ⟨threshold, rfl⟩, ?_,
    dvd_mul_of_dvd_left (dvd_pow_self q positive.ne') _⟩
  rw [prime_support hq hm positive]
  intro p hp
  rcases mem_insert.mp hp with rfl | hp
  · exact le_rfl
  · exact (hm.2 p hp).le

theorem primeLift_of_member (hq : q.Prime) (hn : member n)
    (support : ∀ p ∈ n.primeFactors, q ≤ p) (divides : q ∣ n) :
    rough q (ordCompl[q] n) ∧ 2 - (q : ℤ) ≤ balance (ordCompl[q] n) ∧
      primeLift q (ordCompl[q] n) = n := by
  obtain ⟨hm, factor⟩ := prime_decomposition hq hn.1 support
  have positive := hq.factorization_pos_of_dvd hn.1.ne' divides
  obtain ⟨threshold, power⟩ := (prime_criterion hq hm positive).mp (by rwa [factor])
  refine ⟨hm, threshold, ?_⟩
  rw [primeLift, ← power, factor]

/-! ## Signed comparisons and a finite search bound -/

theorem primeUnder_nonneg {e : ℤ} (he : 0 ≤ e) :
    primeUnder q limit m e ↔ q ^ e.toNat * m ≤ limit := by
  rw [primeUnder, show (-e).toNat = 0 by omega, pow_zero, mul_one]

theorem primeUnder_nonpos {e : ℤ} (he : e ≤ 0) :
    primeUnder q limit m e ↔ m ≤ limit * q ^ (-e).toNat := by
  rw [primeUnder, show e.toNat = 0 by omega, pow_zero, one_mul]

theorem primeUnder_zero : primeUnder q limit m 0 ↔ m ≤ limit := by
  simp [primeUnder]

theorem primeUnder_lift (threshold : 2 - (q : ℤ) ≤ balance m) :
    primeUnder q limit m ((q : ℤ) - 1 + balance m) ↔ primeLift q m ≤ limit :=
  primeUnder_nonneg (by omega)

theorem primeUnder_of_le {e f : ℤ} (hq : 0 < q) (lower : e ≤ f)
    (fits : primeUnder q limit m f) : primeUnder q limit m e := by
  unfold primeUnder
  calc
    _ ≤ q ^ f.toNat * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by omega))
    _ ≤ limit * q ^ (-f).toNat := fits
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by omega))

theorem primeUnder_of_le_base {r : ℕ} {e : ℤ} (larger : q ≤ r) (he : e ≤ 0)
    (fits : primeUnder q limit m e) : primeUnder r limit m e := by
  rw [primeUnder_nonpos he] at fits ⊢
  exact fits.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left larger _))

theorem rough.pow_bigOmega_le (hm : rough q m) : (q + 1) ^ bigOmega m ≤ m := by
  unfold bigOmega
  rw [← prod_pow_eq_pow_sum]
  apply le_trans _ (Nat.prod_primeFactors_pow_factorization hm.1.ne').ge
  exact prod_le_prod fun p hp => Nat.pow_le_pow_left (hm.2 p hp) _

-- Bernoulli's inequality with d = q(q - 1) gives (1 + 1/q)^d ≥ q.
private theorem prime_growth (hq : q.Prime) :
    q ^ (q * (q - 1) + 1) ≤ (q + 1) ^ (q * (q - 1)) := by
  let d := q * (q - 1)
  have hd : 0 < d := Nat.mul_pos hq.pos (Nat.sub_pos_of_lt hq.one_lt)
  have term : d * q ^ (d - 1) = (q - 1) * q ^ d := by
    change q * (q - 1) * q ^ (d - 1) = _
    rw [mul_comm q (q - 1), mul_assoc, ← pow_succ', Nat.sub_add_cancel hd]
  have lower := pow_add_mul_le_add_pow (Nat.zero_le q) (Nat.zero_le (2 * q + 1)) d
  rw [Nat.cast_id, mul_one, term, add_comm (q ^ d), ← add_one_mul,
    Nat.sub_add_cancel (show 1 ≤ q from hq.pos), ← pow_succ'] at lower
  exact lower

/-- A uniform polynomial bound for both cutoffs, including when `e` is negative.
The denominator has at most `bigOmega m` copies of `q`, whereas each factor
of `m` is at least `q + 1`. At `q = 2` this gives the cubic bound. -/
theorem primeUnder_bound {e : ℤ} (hq : q.Prime) (hm : rough q m)
    (fits : primeUnder q limit m e) (higher : balance m ≤ e) :
    m ≤ limit ^ (q * (q - 1) + 1) := by
  have support : m.primeFactors.card ≤ primeSum m := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun p hp => Nat.pos_of_mem_primeFactors hp
  have powers : (-e).toNat ≤ bigOmega m := by
    unfold balance at higher
    omega
  let d := q * (q - 1)
  have denominator : (q ^ (-e).toNat) ^ (d + 1) ≤ m ^ d := by
    calc
      _ ≤ (q ^ bigOmega m) ^ (d + 1) :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right hq.pos powers) _
      _ = (q ^ (d + 1)) ^ bigOmega m := pow_right_comm _ _ _
      _ ≤ ((q + 1) ^ d) ^ bigOmega m := Nat.pow_le_pow_left (prime_growth hq) _
      _ = ((q + 1) ^ bigOmega m) ^ d := pow_right_comm _ _ _
      _ ≤ m ^ d := Nat.pow_le_pow_left hm.pow_bigOmega_le _
  have within : m ≤ limit * q ^ (-e).toNat :=
    (Nat.le_mul_of_pos_left m (Nat.pow_pos hq.pos)).trans fits
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hm.1 (n := d))
  calc
    m * m ^ d = m ^ (d + 1) := (pow_succ' _ _).symm
    _ ≤ (limit * q ^ (-e).toNat) ^ (d + 1) := Nat.pow_le_pow_left within _
    _ = limit ^ (d + 1) * (q ^ (-e).toNat) ^ (d + 1) := mul_pow _ _ _
    _ ≤ limit ^ (d + 1) * m ^ d := Nat.mul_le_mul_left _ denominator

/-! ## The finite sets and their exact membership tests -/

/-- Solutions with no prime factor below `q`, including `1` when `1 ≤ limit`. -/
noncomputable def primeMembers (q limit : ℕ) : Finset ℕ := by
  classical
  exact (members limit).filter fun n => ∀ p ∈ n.primeFactors, q ≤ p

/-- The relaxed count uses the formal exponent `q - 1 + D` with either sign. -/
noncomputable def primeRelaxed (q limit : ℕ) : Finset ℕ := by
  classical
  exact (range (limit ^ (q * (q - 1) + 1) + 1)).filter fun m =>
    rough q m ∧ primeUnder q limit m ((q : ℤ) - 1 + balance m)

/-- The larger cutoff uses `D` instead of `q - 1 + D`. -/
noncomputable def primeExceptional (q limit : ℕ) : Finset ℕ := by
  classical
  exact (range (limit ^ (q * (q - 1) + 1) + 1)).filter fun m =>
    rough q m ∧ balance m ≤ 0 ∧ primeUnder q limit m (balance m)

noncomputable def primeValidLifts (q limit : ℕ) : Finset ℕ :=
  (primeRelaxed q limit).filter fun m => 2 - (q : ℤ) ≤ balance m

noncomputable def primeAbsent (q limit : ℕ) : Finset ℕ :=
  (primeExceptional q limit).filter fun m => balance m = 0

noncomputable def primeDiscarded (q limit : ℕ) : Finset ℕ :=
  (primeRelaxed q limit).filter fun m => ¬ 2 - (q : ℤ) ≤ balance m

theorem in_primeMembers :
    n ∈ primeMembers q limit ↔ n ≤ limit ∧ member n ∧ ∀ p ∈ n.primeFactors, q ≤ p := by
  classical
  simp only [primeMembers, members, mem_filter, mem_range, Nat.lt_succ_iff, and_assoc]

theorem primeMembers_two (limit : ℕ) : primeMembers 2 limit = members limit := by
  classical
  ext n
  rw [primeMembers, mem_filter]
  exact ⟨fun h => h.1, fun hn => ⟨hn, fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le⟩⟩

theorem in_primeRelaxed (hq : q.Prime) :
    m ∈ primeRelaxed q limit ↔
      rough q m ∧ primeUnder q limit m ((q : ℤ) - 1 + balance m) := by
  classical
  rw [primeRelaxed, mem_filter, mem_range, Nat.lt_succ_iff]
  have := hq.pos
  exact ⟨fun h => h.2, fun h => ⟨primeUnder_bound hq h.1 h.2 (by omega), h⟩⟩

theorem in_primeExceptional (hq : q.Prime) :
    m ∈ primeExceptional q limit ↔
      rough q m ∧ balance m ≤ 0 ∧ primeUnder q limit m (balance m) := by
  classical
  rw [primeExceptional, mem_filter, mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => h.2, fun h => ⟨primeUnder_bound hq h.1 h.2.2 le_rfl, h⟩⟩

theorem in_primeValidLifts (hq : q.Prime) :
    m ∈ primeValidLifts q limit ↔ rough q m ∧ 2 - (q : ℤ) ≤ balance m ∧
      primeUnder q limit m ((q : ℤ) - 1 + balance m) := by
  rw [primeValidLifts, mem_filter, in_primeRelaxed hq]
  exact ⟨fun ⟨⟨hm, fits⟩, sign⟩ => ⟨hm, sign, fits⟩,
    fun ⟨hm, sign, fits⟩ => ⟨⟨hm, fits⟩, sign⟩⟩

theorem in_primeAbsent (hq : q.Prime) :
    m ∈ primeAbsent q limit ↔ rough q m ∧ balance m = 0 ∧ primeUnder q limit m (balance m) := by
  rw [primeAbsent, mem_filter, in_primeExceptional hq]
  exact ⟨fun ⟨⟨hm, _, fits⟩, zero⟩ => ⟨hm, zero, fits⟩,
    fun ⟨hm, zero, fits⟩ => ⟨⟨hm, zero.le, fits⟩, zero⟩⟩

theorem in_primeDiscarded (hq : q.Prime) :
    m ∈ primeDiscarded q limit ↔ rough q m ∧ (q : ℤ) - 1 + balance m ≤ 0 ∧
      primeUnder q limit m ((q : ℤ) - 1 + balance m) := by
  rw [primeDiscarded, mem_filter, in_primeRelaxed hq]
  exact ⟨fun ⟨⟨hm, fits⟩, sign⟩ => ⟨hm, by omega, fits⟩,
    fun ⟨hm, sign, fits⟩ => ⟨⟨hm, fits⟩, by omega⟩⟩

/-! ## Exact split and discrepancy -/

theorem primeLift_injOn (hq : q.Prime) (limit : ℕ) :
    Set.InjOn (primeLift q) (primeValidLifts q limit) := by
  intro m hm n hn same
  exact primeLift_injective hq ((in_primeValidLifts hq).mp hm).1
    ((in_primeValidLifts hq).mp hn).1 same

theorem primeValidLifts_image (hq : q.Prime) (limit : ℕ) :
    (primeValidLifts q limit).image (primeLift q) =
      (primeMembers q limit).filter fun n => q ∣ n := by
  ext n
  rw [mem_image, mem_filter, in_primeMembers]
  constructor
  · rintro ⟨m, valid, rfl⟩
    obtain ⟨hm, threshold, fits⟩ := (in_primeValidLifts hq).mp valid
    obtain ⟨balanced, support, divides⟩ := primeLift_spec hq hm threshold
    exact ⟨⟨(primeUnder_lift threshold).mp fits, balanced, support⟩, divides⟩
  · rintro ⟨⟨fits, balanced, support⟩, divides⟩
    obtain ⟨hm, threshold, lifts⟩ := primeLift_of_member hq balanced support divides
    refine ⟨_, (in_primeValidLifts hq).mpr ⟨hm, threshold,
      (primeUnder_lift threshold).mpr ?_⟩, lifts⟩
    rwa [lifts]

theorem primeAbsent_eq (hq : q.Prime) (limit : ℕ) :
    primeAbsent q limit = (primeMembers q limit).filter fun n => ¬ q ∣ n := by
  ext n
  rw [in_primeAbsent hq, mem_filter, in_primeMembers, membership]
  constructor
  · rintro ⟨hm, zero, fits⟩
    rw [zero, primeUnder_zero] at fits
    exact ⟨⟨fits, ⟨hm.1, zero⟩, fun p hp => (hm.2 p hp).le⟩, hm.not_dvd hq⟩
  · rintro ⟨⟨fits, ⟨positive, zero⟩, support⟩, absent⟩
    refine ⟨rough_of_not_dvd positive support absent, zero, ?_⟩
    rwa [zero, primeUnder_zero]

/-- The split also holds with an arbitrary weight on each solution. -/
theorem prime_exact_sum {α : Type*} [AddCommMonoid α] (hq : q.Prime) (limit : ℕ) (f : ℕ → α) :
    ∑ n ∈ primeMembers q limit, f n =
      (∑ m ∈ primeValidLifts q limit, f (primeLift q m)) + ∑ m ∈ primeAbsent q limit, f m := by
  rw [← sum_filter_add_sum_filter_not _ (fun n => q ∣ n), ← primeValidLifts_image hq,
    ← primeAbsent_eq hq, sum_image (primeLift_injOn hq limit)]

/-- Equation (4), with the exact signed-power cutoffs in `in_primeValidLifts`
and `in_primeAbsent`. -/
theorem prime_exact_count (hq : q.Prime) (limit : ℕ) :
    (primeMembers q limit).card =
      (primeValidLifts q limit).card + (primeAbsent q limit).card := by
  simpa using prime_exact_sum hq limit (fun _ => (1 : ℕ))

theorem prime_relaxed_split (q limit : ℕ) :
    (primeRelaxed q limit).card =
      (primeValidLifts q limit).card + (primeDiscarded q limit).card := by
  rw [primeValidLifts, primeDiscarded, card_filter_add_card_filter_not]

theorem prime_discrepancy (hq : q.Prime) (limit : ℕ) :
    ((primeRelaxed q limit).card : ℝ) - (primeMembers q limit).card =
      (primeDiscarded q limit).card - ((primeAbsent q limit).card : ℝ) := by
  rw [prime_relaxed_split, prime_exact_count hq, Nat.cast_add, Nat.cast_add,
    add_sub_add_left_eq_sub]

theorem primeDiscarded_subset (hq : q.Prime) (limit : ℕ) :
    primeDiscarded q limit ⊆ primeExceptional q limit := by
  intro m discarded
  obtain ⟨hm, sign, fits⟩ := (in_primeDiscarded hq).mp discarded
  have := hq.pos
  exact (in_primeExceptional hq).mpr ⟨hm, by omega, primeUnder_of_le hq.pos (by omega) fits⟩

theorem primeAbsent_subset (q limit : ℕ) :
    primeAbsent q limit ⊆ primeExceptional q limit :=
  filter_subset _ _

/-- Equation (5) for every prime and every natural cutoff, including zero. -/
theorem prime_finite_error (hq : q.Prime) (limit : ℕ) :
    |((primeMembers q limit).card : ℝ) - (primeRelaxed q limit).card| ≤
      (primeExceptional q limit).card := by
  rw [abs_sub_comm, prime_discrepancy hq, abs_sub_le_iff]
  constructor
  · exact (sub_le_self _ (Nat.cast_nonneg _)).trans
      (Nat.cast_le.mpr (card_le_card (primeDiscarded_subset hq limit)))
  · exact (sub_le_self _ (Nat.cast_nonneg _)).trans
      (Nat.cast_le.mpr (card_le_card (primeAbsent_subset q limit)))

#print axioms prime_criterion_all
#print axioms primeUnder_bound
#print axioms in_primeRelaxed
#print axioms in_primeExceptional
#print axioms prime_exact_sum
#print axioms prime_exact_count
#print axioms prime_discrepancy
#print axioms prime_finite_error

end Sidep.PrimeBalance
