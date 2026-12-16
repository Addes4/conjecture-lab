module

public import ShiftedDivisors
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large dense divisors and the separation count (Lemmas 3 and 4)

The maximal dense divisor can be recognized by testing the complementary factor.
This gives a unique factorization, including when the complementary factor is one.
All cutoffs and the density parameter are real; the integers being counted are positive.
-/

@[expose] public section

namespace Sidep.ShiftedDivisors

open Finset Real

/-- Product of the complete prime powers of `m` belonging to primes strictly below `p`. -/
def primePrefix (m p : ℕ) : ℕ :=
  ∏ q ∈ m.primeFactors with q < p, q ^ m.factorization q

/-- Test every factorization. `tDense_iff_primePrefix` shows that it suffices to
test just the ordered prime-power prefixes, as in the manuscript. -/
structure TDense (t : ℝ) (m : ℕ) : Prop where
  pos : 0 < m
  bound : ∀ {a b : ℕ}, m = a * b → 1 < b → (b.minFac : ℝ) ≤ t * a

/-- The strict condition `P⁻(r) > y`. Quantifying over the primes makes it true for `1`. -/
structure Rough (y : ℝ) (r : ℕ) : Prop where
  pos : 0 < r
  gt : ∀ {p : ℕ}, p.Prime → p ∣ r → y < p

variable {m w r d p : ℕ} {t y Z R : ℝ}

private theorem prime_of_filtered_product {P : ℕ → Prop} [DecidablePred P]
    (hp : p.Prime) (h : p ∣ ∏ q ∈ m.primeFactors with P q, q ^ m.factorization q) : P p := by
  obtain ⟨q, member, divides⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  obtain ⟨factor, property⟩ := mem_filter.mp member
  have equal := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors factor)).mp
    (hp.dvd_of_dvd_pow divides)
  exact equal.symm ▸ property

theorem primePrefix_split (hm : 0 < m) (p : ℕ) :
    ∃ r : ℕ, m = primePrefix m p * r ∧
      (∀ q : ℕ, q.Prime → q ∣ primePrefix m p → q < p) ∧
      (∀ q : ℕ, q.Prime → q ∣ r → p ≤ q) := by
  refine ⟨∏ q ∈ m.primeFactors with ¬q < p, q ^ m.factorization q, ?_, ?_, ?_⟩
  · rw [primePrefix, prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_pow_factorization hm.ne'
  · exact fun _ hq divides => prime_of_filtered_product (P := (· < p)) hq divides
  · exact fun _ hq divides =>
      not_lt.mp (prime_of_filtered_product (P := fun q => ¬q < p) hq divides)

/-- In any split with the stated cutoff, the first factor consists of *full* powers. -/
theorem primePrefix_eq (hm : 0 < m) (split : m = w * r)
    (small : ∀ q : ℕ, q.Prime → q ∣ w → q < p)
    (large : ∀ q : ℕ, q.Prime → q ∣ r → p ≤ q) :
    primePrefix m p = w := by
  obtain ⟨s, other, left, right⟩ := primePrefix_split hm p
  apply Nat.dvd_antisymm
  · have coprime : (primePrefix m p).Coprime r := Nat.coprime_of_dvd fun q hq h1 h2 =>
      (left q hq h1).not_ge (large q hq h2)
    exact coprime.dvd_of_dvd_mul_right ⟨s, split.symm.trans other⟩
  · have coprime : w.Coprime s := Nat.coprime_of_dvd fun q hq h1 h2 =>
      (small q hq h1).not_ge (right q hq h2)
    exact coprime.dvd_of_dvd_mul_right ⟨r, other.symm.trans split⟩

/-- Exactly the prime growth test in Section 3, with the empty product equal to one. -/
theorem tDense_iff_primePrefix (ht : 2 ≤ t) :
    TDense t m ↔ 0 < m ∧ ∀ p ∈ m.primeFactors, (p : ℝ) ≤ t * primePrefix m p := by
  constructor
  · intro dense
    refine ⟨dense.pos, fun p member => ?_⟩
    obtain ⟨hp, divides, _⟩ := Nat.mem_primeFactors.mp member
    obtain ⟨s, split, left, right⟩ := primePrefix_split dense.pos p
    rw [split] at divides
    have hs := (hp.dvd_mul.mp divides).resolve_left fun h => (left p hp h).false
    have positive : 0 < s := Nat.pos_of_dvd_of_pos
      ⟨primePrefix m p, split.trans (mul_comm _ _)⟩ dense.pos
    have big := hp.one_lt.trans_le (Nat.le_of_dvd positive hs)
    exact (Nat.cast_le.mpr (right _ (Nat.minFac_prime big.ne') (Nat.minFac_dvd s))).trans
      (dense.bound split big)
  · rintro ⟨hm, test⟩
    refine ⟨hm, ?_⟩
    intro a b split big
    have hp := Nat.minFac_prime big.ne'
    have member : b.minFac ∈ m.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp, (Nat.minFac_dvd b).trans ⟨a, by rw [split, mul_comm]⟩, hm.ne'⟩
    obtain ⟨s, other, left, _⟩ := primePrefix_split hm b.minFac
    have coprime : (primePrefix m b.minFac).Coprime b :=
      Nat.coprime_of_dvd fun q hq h1 h2 =>
        (left q hq h1).not_ge (Nat.minFac_le_of_dvd hq.two_le h2)
    have divides := coprime.dvd_of_dvd_mul_right (m := a) ⟨s, split.symm.trans other⟩
    have positive := Nat.pos_of_dvd_of_pos (show a ∣ m from ⟨b, split⟩) hm
    exact (test _ member).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_of_dvd positive divides)) (by linarith))

theorem tDense_one (t : ℝ) : TDense t 1 := by
  refine ⟨Nat.one_pos, ?_⟩
  intro a b split big
  exact (big.not_ge (Nat.le_of_dvd Nat.one_pos ⟨a, by rw [split, mul_comm]⟩)).elim

theorem rough_one (y : ℝ) : Rough y 1 :=
  ⟨Nat.one_pos, fun hp divides => (hp.ne_one (Nat.dvd_one.mp divides)).elim⟩

theorem Rough.of_dvd (rough : Rough y m) (divides : d ∣ m) : Rough y d :=
  ⟨Nat.pos_of_dvd_of_pos divides rough.pos, fun hp hd => rough.gt hp (hd.trans divides)⟩

theorem Rough.mono {x : ℝ} (rough : Rough y m) (le : x ≤ y) : Rough x m :=
  ⟨rough.pos, fun hp divides => le.trans_lt (rough.gt hp divides)⟩

theorem TDense.mono {t' : ℝ} (dense : TDense t m) (le : t ≤ t') : TDense t' m :=
  ⟨dense.pos, fun split big =>
    (dense.bound split big).trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))⟩

/-- Adjoining a permitted prime preserves density, even at a repeated prime. -/
theorem TDense.mul_prime (dense : TDense t m) (ht : 2 ≤ t)
    (hp : p.Prime) (fits : (p : ℝ) ≤ t * m) : TDense t (m * p) := by
  refine ⟨Nat.mul_pos dense.pos hp.pos, ?_⟩
  intro a b split big
  have divides : p ∣ a * b := ⟨m, split.symm.trans (mul_comm m p)⟩
  rcases hp.dvd_mul.mp divides with left | right
  · obtain ⟨a, rfl⟩ := left
    have eq : m = a * b := Nat.mul_right_cancel hp.pos (by rw [split]; ac_rfl)
    exact (dense.bound eq big).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left a hp.pos)) (by linarith))
  · obtain ⟨b, rfl⟩ := right
    have eq : m = a * b := Nat.mul_right_cancel hp.pos (by rw [split]; ac_rfl)
    have positive := Nat.pos_of_dvd_of_pos (show b ∣ m from ⟨a, eq.trans (mul_comm _ _)⟩)
      dense.pos
    rcases eq_or_lt_of_le (show 1 ≤ b from positive) with one | more
    · simpa [← one, hp.minFac_eq, eq] using fits
    · have lower := Nat.minFac_le_of_dvd (Nat.minFac_prime more.ne').two_le
        (dvd_mul_of_dvd_right (Nat.minFac_dvd b) p)
      exact (Nat.cast_le.mpr lower).trans (dense.bound eq more)

theorem TDense.mul_prime_pow (dense : TDense t m) (ht : 2 ≤ t)
    (hp : p.Prime) (fits : (p : ℝ) ≤ t * m) (a : ℕ) : TDense t (m * p ^ a) := by
  induction a with
  | zero => simpa
  | succ a ih =>
    rw [pow_succ, ← mul_assoc]
    exact ih.mul_prime ht hp (fits.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_right m (pow_pos hp.pos a))) (by linarith)))

/-- Initial products inherit density, in contrast to arbitrary divisors. -/
theorem TDense.of_ordered (dense : TDense t m) (split : m = w * r)
    (order : ∀ p : ℕ, p.Prime → p ∣ w → ∀ q : ℕ, q.Prime → q ∣ r → p < q) :
    TDense t w := by
  have rpos := Nat.pos_of_dvd_of_pos (show r ∣ m from ⟨w, split.trans (mul_comm _ _)⟩)
    dense.pos
  refine ⟨Nat.pos_of_dvd_of_pos ⟨r, split⟩ dense.pos, ?_⟩
  intro a b eq big
  have large := big.trans_le (Nat.le_mul_of_pos_right b rpos)
  have prime := Nat.minFac_prime large.ne'
  have le : b.minFac ≤ (b * r).minFac := by
    rcases prime.dvd_mul.mp (Nat.minFac_dvd _) with left | right
    · exact Nat.minFac_le_of_dvd prime.two_le left
    · have divides : b ∣ w := ⟨a, eq.trans (mul_comm _ _)⟩
      exact (order _ (Nat.minFac_prime big.ne') ((Nat.minFac_dvd b).trans divides)
        _ prime right).le
  exact (Nat.cast_le.mpr le).trans (dense.bound (by rw [split, eq, mul_assoc]) large)

/-- Induct along the increasing complete prime powers of a positive dense number.
The step receives the growth test and the fact that the new prime divides `m`. -/
theorem TDense.induction_prime_powers {P : ℕ → Prop} (dense : TDense t m) (base : P 1)
    (step : ∀ u p a : ℕ, TDense t u → P u → p.Prime → p ∣ m → 0 < a →
      (∀ q : ℕ, q.Prime → q ∣ u → q < p) → (p : ℝ) ≤ t * u → P (u * p ^ a)) :
    P m := by
  suffices ∀ n : ℕ, n ∣ m → TDense t n → P n from this m dvd_rfl dense
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro divides record
    rcases eq_or_lt_of_le (show 1 ≤ n from record.pos) with one | large
    · exact one ▸ base
    obtain ⟨p, hp, maximal⟩ := exists_max_image n.primeFactors id
      (Nat.nonempty_primeFactors.mpr large)
    have prime := Nat.prime_of_mem_primeFactors hp
    have factor := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨a, u, absent, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd record.pos.ne' p prime.ne_one
    have positive : 0 < a := by
      rcases a.eq_zero_or_pos with rfl | pos
      · simp only [pow_zero, one_mul] at eq
        exact (absent (eq ▸ factor)).elim
      · exact pos
    have split := eq.trans (mul_comm _ _)
    have left : u ∣ n := ⟨p ^ a, split⟩
    have lower : ∀ q : ℕ, q.Prime → q ∣ u → q < p := by
      intro q hq divisor
      have le : q ≤ p := maximal _ (Nat.mem_primeFactors.mpr
        ⟨hq, divisor.trans left, record.pos.ne'⟩)
      exact lt_of_le_of_ne le (fun same => absent (same ▸ divisor))
    have ordered : ∀ q : ℕ, q.Prime → q ∣ u → ∀ l : ℕ, l.Prime → l ∣ p ^ a → q < l := by
      intro q hq divisor l hl occurs
      rw [(Nat.prime_dvd_prime_iff_eq hl prime).mp (hl.dvd_of_dvd_pow occurs)]
      exact lower q hq divisor
    have initial := record.of_ordered split ordered
    have power := one_lt_pow₀ prime.one_lt positive.ne'
    have smaller : u < n := by
      rw [split]
      simpa using Nat.mul_lt_mul_of_pos_left power initial.pos
    have growth := record.bound split power
    rw [prime.pow_minFac positive.ne'] at growth
    rw [split]
    exact step u p a initial (ih u smaller (left.trans divides) initial) prime
      (factor.trans divides) positive lower growth

/-- Removing a divisor costs at most that factor in the density parameter (Section 4). -/
theorem TDense.div (dense : TDense t m) (divides : d ∣ m) :
    TDense (t * d) (m / d) := by
  have eq := (Nat.mul_div_cancel' divides).symm
  refine ⟨Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd divides) dense.pos, ?_⟩
  intro a b split big
  have other : m = d * a * b := by rw [mul_assoc, ← split]; exact eq
  simpa [Nat.cast_mul, mul_assoc] using dense.bound other big

/-- A dense divisor cannot reach into a rough complementary factor. No assumption
of density on `w` itself is needed here. -/
theorem TDense.dvd_of_rough (dense : TDense t d) (ht : 2 ≤ t) (hw : 0 < w)
    (rough : Rough (t * w) r) (divides : d ∣ w * r) : d ∣ w := by
  obtain ⟨a, b, left, right, eq⟩ := dvd_mul.mp divides
  have positive := Nat.pos_of_dvd_of_pos right rough.pos
  rcases eq_or_lt_of_le (show 1 ≤ b from positive) with one | big
  · simpa [eq, ← one] using left
  · have upper := (dense.bound eq big).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_of_dvd hw left)) (by linarith))
    exact ((rough.gt (Nat.minFac_prime big.ne') ((Nat.minFac_dvd b).trans right)).not_ge
      upper).elim

/-- Certificate of a maximal prefix: the next prime, if any, fails the growth test. -/
structure IsDensePrefix (t : ℝ) (m w r : ℕ) : Prop where
  product : m = w * r
  dense : TDense t w
  rough : Rough (t * w) r

theorem IsDensePrefix.dvd (h : IsDensePrefix t m w r) (ht : 2 ≤ t)
    (dense : TDense t d) (divides : d ∣ m) : d ∣ w :=
  dense.dvd_of_rough ht h.dense.pos h.rough (h.product ▸ divides)

theorem IsDensePrefix.unique {w' r' : ℕ} (h : IsDensePrefix t m w r) (ht : 2 ≤ t)
    (other : IsDensePrefix t m w' r') : w = w' ∧ r = r' := by
  have equal := Nat.dvd_antisymm (other.dvd ht h.dense ⟨r, h.product⟩)
    (h.dvd ht other.dense ⟨r', other.product⟩)
  subst w'
  exact ⟨rfl, Nat.mul_left_cancel h.dense.pos (h.product.symm.trans other.product)⟩

theorem IsDensePrefix.primePrefix_eq (h : IsDensePrefix t m w r) (ht : 2 ≤ t) :
    primePrefix m (⌊t * w⌋₊ + 1) = w := by
  have hm := h.product.symm ▸ Nat.mul_pos h.dense.pos h.rough.pos
  apply Sidep.ShiftedDivisors.primePrefix_eq hm h.product
  · intro q hq divides
    have le : (q : ℝ) ≤ t * w := calc
      _ ≤ (w : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd h.dense.pos divides)
      _ ≤ _ := le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
    exact Nat.lt_succ_of_le (Nat.le_floor le)
  · intro q hq divides
    exact (Nat.floor_lt' hq.ne_zero).mpr (h.rough.gt hq divides)

theorem IsDensePrefix.coprime (h : IsDensePrefix t m w r) (ht : 2 ≤ t) :
    w.Coprime r := by
  refine Nat.coprime_of_dvd fun p hp left right => ?_
  exact (h.rough.gt hp right).not_ge <|
    (Nat.cast_le.mpr (Nat.le_of_dvd h.dense.pos left)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))

theorem IsDensePrefix.ordered (h : IsDensePrefix t m w r) (ht : 2 ≤ t) :
    ∀ p : ℕ, p.Prime → p ∣ w → ∀ q : ℕ, q.Prime → q ∣ r → p < q := by
  intro p _ left q hq right
  have le : (p : ℝ) ≤ t * w :=
    (Nat.cast_le.mpr (Nat.le_of_dvd h.dense.pos left)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
  exact Nat.cast_lt.mp (le.trans_lt (h.rough.gt hq right))

/-- The unique pair is obtained by maximizing an ordinary finite set of divisors.
The prime-extension argument supplies strict roughness at the boundary. -/
theorem existsUnique_densePrefix (hm : 0 < m) (ht : 2 ≤ t) :
    ∃! pair : ℕ × ℕ, IsDensePrefix t m pair.1 pair.2 := by
  classical
  let candidates := m.divisors.filter (TDense t)
  have one : 1 ∈ candidates :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩, tDense_one t⟩
  obtain ⟨w, member, maximal⟩ := exists_max_image candidates id ⟨1, one⟩
  obtain ⟨divisor, dense⟩ := mem_filter.mp member
  obtain ⟨r, split⟩ := Nat.dvd_of_mem_divisors divisor
  have positive := Nat.pos_of_dvd_of_pos (show r ∣ m from ⟨w, split.trans (mul_comm _ _)⟩) hm
  have rough : Rough (t * w) r := by
    refine ⟨positive, ?_⟩
    intro p hp divides
    by_contra! le
    have larger : w * p ∈ candidates := by
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hm.ne'⟩, dense.mul_prime ht hp le⟩
      rw [split]
      exact Nat.mul_dvd_mul_left w divides
    have gt : w < w * p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt dense.pos
    exact gt.not_ge (maximal _ larger)
  have h : IsDensePrefix t m w r := ⟨split, dense, rough⟩
  refine ⟨(w, r), h, ?_⟩
  rintro ⟨v, s⟩ other
  exact Prod.ext (other.unique ht h).1 (other.unique ht h).2

theorem IsDensePrefix.remainder_le_iff (h : IsDensePrefix t m w r) (ht : 2 ≤ t) :
    (r : ℝ) ≤ R ↔ ∃ d : ℕ, d ∣ m ∧ TDense t d ∧ ((m / d : ℕ) : ℝ) ≤ R := by
  have quotient : m / w = r := by rw [h.product, Nat.mul_div_cancel_left _ h.dense.pos]
  constructor
  · exact fun small => ⟨w, ⟨r, h.product⟩, h.dense, by rwa [quotient]⟩
  · rintro ⟨d, divides, dense, small⟩
    have le := Nat.le_of_dvd h.dense.pos (h.dvd ht dense divides)
    rw [← quotient]
    exact (Nat.cast_le.mpr (Nat.div_le_div_left le dense.pos)).trans small

/-- Section 4 only needs to check prime growth at ordered splits with a large tail. -/
theorem exists_densePrefix_of_growth (hm : 0 < m) (ht : 2 ≤ t) (hR : 1 ≤ R)
    (growth : ∀ w r : ℕ, m = w * r →
      (∀ p : ℕ, p.Prime → p ∣ w → ∀ q : ℕ, q.Prime → q ∣ r → p < q) →
      R < r → (r.minFac : ℝ) ≤ t * w) :
    ∃ w r : ℕ, IsDensePrefix t m w r ∧ (r : ℝ) ≤ R := by
  obtain ⟨⟨w, r⟩, h, _⟩ := existsUnique_densePrefix hm ht
  change IsDensePrefix t m w r at h
  refine ⟨w, r, h, ?_⟩
  by_contra! large
  have ne : r ≠ 1 := by
    intro eq
    rw [eq, Nat.cast_one] at large
    exact large.not_ge hR
  exact (h.rough.gt (Nat.minFac_prime ne) (Nat.minFac_dvd r)).not_ge
    (growth _ _ h.product (h.ordered ht) large)

/-! ## Exact finite counts -/

open scoped Classical

/-- The set counted by `D(Z,t)`, including `1` when `Z ≥ 1`. -/
noncomputable def denseUpTo (Z t : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊Z⌋₊).filter (TDense t)

/-- The set counted by `Φ(Z,y)`; every prime factor must be strictly larger than `y`. -/
noncomputable def roughUpTo (Z y : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊Z⌋₊).filter (Rough y)

/-- The set in Lemma 3. The quotient in the test is exact because `d ∣ m`. -/
noncomputable def largeDenseDivisors (Z R t : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊Z⌋₊).filter fun m =>
    ∃ d : ℕ, d ∣ m ∧ TDense t d ∧ ((m / d : ℕ) : ℝ) ≤ R

theorem mem_denseUpTo :
    m ∈ denseUpTo Z t ↔ (m : ℝ) ≤ Z ∧ TDense t m := by
  rw [denseUpTo, mem_filter, mem_Ioc]
  exact ⟨fun ⟨⟨pos, le⟩, dense⟩ => ⟨(Nat.le_floor_iff' pos.ne').mp le, dense⟩,
    fun ⟨le, dense⟩ => ⟨⟨dense.pos, Nat.le_floor le⟩, dense⟩⟩

theorem mem_roughUpTo :
    m ∈ roughUpTo Z y ↔ (m : ℝ) ≤ Z ∧ Rough y m := by
  rw [roughUpTo, mem_filter, mem_Ioc]
  exact ⟨fun ⟨⟨pos, le⟩, rough⟩ => ⟨(Nat.le_floor_iff' pos.ne').mp le, rough⟩,
    fun ⟨le, rough⟩ => ⟨⟨rough.pos, Nat.le_floor le⟩, rough⟩⟩

theorem mem_largeDenseDivisors :
    m ∈ largeDenseDivisors Z R t ↔
      0 < m ∧ (m : ℝ) ≤ Z ∧ ∃ d : ℕ, d ∣ m ∧ TDense t d ∧ ((m / d : ℕ) : ℝ) ≤ R := by
  rw [largeDenseDivisors, mem_filter, mem_Ioc]
  exact ⟨fun ⟨⟨pos, le⟩, h⟩ => ⟨pos, (Nat.le_floor_iff' pos.ne').mp le, h⟩,
    fun ⟨pos, le, h⟩ => ⟨⟨pos, Nat.le_floor le⟩, h⟩⟩

/-- For a fixed prefix `w`, the remaining factor lies below both `R` and `Z/w`. -/
theorem largeDenseDivisors_eq_biUnion (Z R : ℝ) (ht : 2 ≤ t) :
    largeDenseDivisors Z R t = (denseUpTo Z t).biUnion fun w =>
      (roughUpTo (min R (Z / w)) (t * w)).image (w * ·) := by
  ext m
  rw [mem_largeDenseDivisors, mem_biUnion]
  constructor
  · rintro ⟨hm, le, witness⟩
    obtain ⟨⟨w, r⟩, h, _⟩ := existsUnique_densePrefix hm ht
    change IsDensePrefix t m w r at h
    have bound := (Nat.cast_le.mpr (Nat.le_of_dvd hm (show w ∣ m from ⟨r, h.product⟩))).trans le
    refine ⟨w, mem_denseUpTo.mpr ⟨bound, h.dense⟩,
      mem_image.mpr ⟨r, mem_roughUpTo.mpr ⟨le_min ((h.remainder_le_iff ht).mpr witness) ?_,
        h.rough⟩, h.product.symm⟩⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr h.dense.pos), mul_comm, ← Nat.cast_mul, ← h.product]
    exact le
  · rintro ⟨w, member, inImage⟩
    obtain ⟨r, hr, rfl⟩ := mem_image.mp inImage
    have dense := (mem_denseUpTo.mp member).2
    obtain ⟨both, rough⟩ := mem_roughUpTo.mp hr
    obtain ⟨small, fits⟩ := le_min_iff.mp both
    refine ⟨Nat.mul_pos dense.pos rough.pos, ?_, w, Nat.dvd_mul_right _ _, dense, ?_⟩
    · rw [Nat.cast_mul, mul_comm]
      exact (le_div_iff₀ (Nat.cast_pos.mpr dense.pos)).mp fits
    · rwa [Nat.mul_div_cancel_left _ dense.pos]

/-- This sum counts integers, not representations: uniqueness makes the union disjoint. -/
theorem largeDenseDivisors_card_eq (Z R : ℝ) (ht : 2 ≤ t) :
    (largeDenseDivisors Z R t).card =
      ∑ w ∈ denseUpTo Z t, (roughUpTo (min R (Z / w)) (t * w)).card := by
  rw [largeDenseDivisors_eq_biUnion Z R ht, card_biUnion]
  · refine sum_congr rfl fun w hw => card_image_of_injective _ ?_
    exact fun _ _ => Nat.mul_left_cancel (mem_denseUpTo.mp hw).2.pos
  · intro w hw v hv ne
    apply disjoint_left.mpr
    intro n left right
    obtain ⟨r, hr, eq⟩ := mem_image.mp left
    obtain ⟨s, hs, other⟩ := mem_image.mp right
    have first : IsDensePrefix t n w r :=
      ⟨eq.symm, (mem_denseUpTo.mp hw).2, (mem_roughUpTo.mp hr).2⟩
    have second : IsDensePrefix t n v s :=
      ⟨other.symm, (mem_denseUpTo.mp hv).2, (mem_roughUpTo.mp hs).2⟩
    exact ne (first.unique ht second).1

/-- The reduction to multiples of `q` in Section 4. Splitting the divisor `q`
between the two factors also works without assuming they are coprime. -/
theorem mem_largeDenseDivisors_div {u v q : ℕ} (ht : 2 ≤ t)
    (dense : TDense t u) (hv : 0 < v) (small : (v : ℝ) ≤ R)
    (fits : ((u * v : ℕ) : ℝ) ≤ Z) (divides : q ∣ u * v) :
    u * v / q ∈ largeDenseDivisors (Z / q) R (t * q) := by
  have positive := Nat.mul_pos dense.pos hv
  have hq := Nat.pos_of_dvd_of_pos divides positive
  refine mem_largeDenseDivisors.mpr
    ⟨Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd divides) positive,
      Nat.cast_div_le.trans (div_le_div_of_nonneg_right fits (Nat.cast_nonneg _)), ?_⟩
  obtain ⟨a, b, left, right, eq⟩ := dvd_mul.mp divides
  have le := Nat.le_of_dvd hq (show a ∣ q from ⟨b, eq⟩)
  have reduced := (dense.div left).mono (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr le) (by linarith : 0 ≤ t))
  rw [eq] at reduced
  rw [eq, ← Nat.div_mul_div_comm left right]
  refine ⟨u / a, Nat.dvd_mul_right _ _, reduced, ?_⟩
  rw [Nat.mul_div_cancel_left _ reduced.pos]
  exact (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans small

/-! ## A rough-number estimate

Multiplication by `1, …, p - 1` is injective on pairs whose other component has
no prime factor below `p`. This bounds the sum of reciprocals. To pass to a count
we write `log n` as a sum of von Mangoldt weights and use Chebyshev's upper bound.
-/

open scoped ArithmeticFunction.vonMangoldt

private theorem half_le_log (hx : 2 ≤ y) : 1 / 2 ≤ log y := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h.trans (Real.log_le_log (by norm_num) hx)

private theorem unit_log_bounds {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ log (x + 1) - log x ∧ log (x + 1) - log x ≤ 1 / x := by
  rw [← Real.log_div (by positivity) hx.ne']
  have ratio : 0 < (x + 1) / x := by positivity
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos ratio)
    rw [inv_div]
    field_simp
    linarith
  · refine (Real.log_le_sub_one_of_pos ratio).trans ?_
    field_simp
    linarith

private theorem harmonic_bounds (n : ℕ) :
    log ((n : ℝ) + 1) ≤ ∑ i ∈ Ioc 0 n, 1 / (i : ℝ) ∧
    (∑ i ∈ Ioc 0 n, 1 / (i : ℝ)) ≤ 1 + log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), Nat.cast_succ]
    have upper := (unit_log_bounds (show 0 < (n : ℝ) + 1 by positivity)).2
    constructor
    · linarith [ih.1]
    · rcases n.eq_zero_or_pos with rfl | positive
      · simp
      · linarith [ih.2, (unit_log_bounds (Nat.cast_pos.mpr positive)).1]

private theorem log_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (log x - log y) ≤ x - y := by
  rw [← Real.log_div hx.ne' hy.ne']
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hy)) hy.le).trans ?_
  field_simp
  linarith

private theorem sum_log_lower (n : ℕ) :
    (n : ℝ) * log n - n ≤ ∑ i ∈ Ioc 0 n, log i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), Nat.cast_succ]
    rcases n.eq_zero_or_pos with rfl | positive
    · norm_num
    · have h := log_gap (show 0 < (n : ℝ) + 1 by positivity) (Nat.cast_pos.mpr positive)
      linarith

private theorem card_mul_log_le {s : Finset ℕ} (hZ : 1 ≤ Z) (sub : s ⊆ Ioc 0 ⌊Z⌋₊) :
    (s.card : ℝ) * log Z ≤ Z + ∑ n ∈ s, log n := by
  have gap : (∑ n ∈ s, (log Z - log n)) ≤ ∑ n ∈ Ioc 0 ⌊Z⌋₊, (log Z - log n) := by
    refine sum_le_sum_of_subset_of_nonneg sub ?_
    intro n hn _
    obtain ⟨pos, le⟩ := mem_Ioc.mp hn
    exact sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr pos)
      ((Nat.le_floor_iff' pos.ne').mp le))
  have hpos := (Nat.one_le_floor_iff Z).mpr hZ
  have bound := log_gap (by linarith : 0 < Z) (Nat.cast_pos.mpr hpos)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero] at gap
  linarith [sum_log_lower ⌊Z⌋₊]

private theorem sum_log_le_of_dvd_closed {s : Finset ℕ}
    (sub : s ⊆ Ioc 0 ⌊Z⌋₊) (closed : ∀ n ∈ s, ∀ d : ℕ, d ∣ n → d ∈ s) :
    (∑ n ∈ s, log n) ≤ 7 * Z * ∑ d ∈ s, 1 / (d : ℝ) := by
  calc
    _ = ∑ n ∈ s, ∑ d ∈ s, if d ∣ n then Λ (n / d) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      have pos := (mem_Ioc.mp (sub hn)).1
      have eq : s.filter (· ∣ n) = n.divisors := by
        ext d
        rw [mem_filter, Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2, pos.ne'⟩, fun h => ⟨closed n hn d h.1, h.1⟩⟩
      rw [← sum_filter, eq, Nat.sum_div_divisors n ArithmeticFunction.vonMangoldt,
        ArithmeticFunction.vonMangoldt_sum]
    _ ≤ ∑ d ∈ s, Chebyshev.psi (Z / d) := by
      rw [sum_comm]
      refine sum_le_sum fun d hd => ?_
      have dpos := (mem_Ioc.mp (sub hd)).1
      rw [← sum_filter, Chebyshev.psi]
      refine sum_le_sum_of_injOn (fun n => n / d) ?_ ?_ (fun _ _ => le_rfl)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      · intro a ha b hb same
        exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
          ((congrArg (· * d) same).trans (Nat.div_mul_cancel (mem_filter.mp hb).2))
      · intro k member
        obtain ⟨n, hn, rfl⟩ := mem_image.mp member
        obtain ⟨record, divides⟩ := mem_filter.mp hn
        obtain ⟨pos, le⟩ := mem_Ioc.mp (sub record)
        refine mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd divides) pos, ?_⟩
        exact Nat.le_floor (Nat.cast_div_le.trans (div_le_div_of_nonneg_right
          ((Nat.le_floor_iff' pos.ne').mp le) (Nat.cast_nonneg d)))
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨pos, le⟩ := mem_Ioc.mp (sub hd)
      have nonneg := (Nat.cast_nonneg d).trans ((Nat.le_floor_iff' pos.ne').mp le)
      have ratio := div_nonneg nonneg (Nat.cast_nonneg d)
      calc
        _ ≤ (log 4 + 4) * (Z / d) := Chebyshev.psi_le_const_mul_self ratio
        _ ≤ 7 * (Z / d) := mul_le_mul_of_nonneg_right
          (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]) ratio
        _ = _ := by ring

/-- Non-strict integer cutoff, useful when the next prime can repeat. -/
private noncomputable def sifted (Z : ℝ) (p : ℕ) : Finset ℕ :=
  (Ioc 0 ⌊Z⌋₊).filter fun r => ∀ q : ℕ, q.Prime → q ∣ r → p ≤ q

private theorem sifted_coprime {a : ℕ} (ha : 0 < a) (small : a < p)
    (hr : r ∈ sifted Z p) : a.Coprime r :=
  Nat.coprime_of_dvd fun q hq left right =>
    ((Nat.le_of_dvd ha left).trans_lt small).not_ge ((mem_filter.mp hr).2 q hq right)

private theorem sifted_pair_injective (Z : ℝ) (p : ℕ) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ↑(Ioc 0 (p - 1) ×ˢ sifted Z p) := by
  rintro ⟨a, r⟩ first ⟨b, s⟩ second same
  obtain ⟨ha, hr⟩ := mem_product.mp first
  obtain ⟨hb, hs⟩ := mem_product.mp second
  obtain ⟨apos, left⟩ := mem_Ioc.mp ha
  obtain ⟨bpos, right⟩ := mem_Ioc.mp hb
  change a * r = b * s at same
  have eq : a = b := Nat.dvd_antisymm
    ((sifted_coprime apos (by omega) hs).dvd_of_dvd_mul_right ⟨r, same.symm⟩)
    ((sifted_coprime bpos (by omega) hr).dvd_of_dvd_mul_right ⟨s, same⟩)
  subst b
  exact Prod.ext rfl (Nat.mul_left_cancel apos same)

private theorem sifted_reciprocal (hp : 2 ≤ p) (hZ : (p : ℝ) ≤ Z) :
    log p * (∑ r ∈ sifted Z p, 1 / (r : ℝ)) ≤ 4 * log Z := by
  have hpf : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  have hZ' : 2 ≤ Z := hpf.trans hZ
  have le := (Nat.le_floor hZ)
  have lower := (harmonic_bounds (p - 1)).1
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, sub_add_cancel] at lower
  calc
    _ ≤ (∑ a ∈ Ioc 0 (p - 1), 1 / (a : ℝ)) * ∑ r ∈ sifted Z p, 1 / (r : ℝ) :=
      mul_le_mul_of_nonneg_right lower (sum_nonneg fun _ _ => by positivity)
    _ = ∑ x ∈ Ioc 0 (p - 1) ×ˢ sifted Z p, 1 / ((x.1 * x.2 : ℕ) : ℝ) := by
      rw [sum_product, sum_mul]
      simp only [mul_sum, Nat.cast_mul, one_div, mul_inv]
    _ ≤ ∑ i ∈ Ioc 0 (⌊Z⌋₊ * ⌊Z⌋₊), 1 / (i : ℝ) := by
      refine sum_le_sum_of_injOn _ (sifted_pair_injective Z p) ?_
        (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
      intro n member
      obtain ⟨⟨a, r⟩, record, rfl⟩ := mem_image.mp member
      obtain ⟨ha, hr⟩ := mem_product.mp record
      obtain ⟨apos, small⟩ := mem_Ioc.mp ha
      obtain ⟨rpos, bound⟩ := mem_Ioc.mp (mem_filter.mp hr).1
      exact mem_Ioc.mpr ⟨Nat.mul_pos apos rpos, Nat.mul_le_mul (by omega) bound⟩
    _ ≤ 1 + log ((⌊Z⌋₊ * ⌊Z⌋₊ : ℕ) : ℝ) := (harmonic_bounds _).2
    _ ≤ _ := by
      have pos : (0 : ℝ) < ⌊Z⌋₊ := Nat.cast_pos.mpr (by omega)
      rw [Nat.cast_mul, Real.log_mul pos.ne' pos.ne']
      linarith [half_le_log hZ', Real.log_le_log pos (Nat.floor_le (by linarith : 0 ≤ Z))]

private theorem sifted_card_mul_log (hp : 2 ≤ p) (hZ : (p : ℝ) ≤ Z) :
    ((sifted Z p).card : ℝ) * log p ≤ 32 * Z := by
  have hpf : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  have hZ' : 2 ≤ Z := hpf.trans hZ
  have closed : ∀ n ∈ sifted Z p, ∀ d : ℕ, d ∣ n → d ∈ sifted Z p := by
    intro n hn d divides
    obtain ⟨record, rough⟩ := mem_filter.mp hn
    obtain ⟨pos, le⟩ := mem_Ioc.mp record
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos divides pos,
      (Nat.le_of_dvd pos divides).trans le⟩, fun q hq h => rough q hq (h.trans divides)⟩
  have sub : sifted Z p ⊆ Ioc 0 ⌊Z⌋₊ := filter_subset _ _
  have count := (card_mul_log_le (by linarith : 1 ≤ Z) sub).trans
    (add_le_add_right (sum_log_le_of_dvd_closed sub closed) Z)
  have hpLog := Real.log_pos (by linarith : (1 : ℝ) < p)
  have hZLog := Real.log_pos (by linarith : 1 < Z)
  apply le_of_mul_le_mul_right _ hZLog
  have main := mul_le_mul_of_nonneg_left (sifted_reciprocal hp hZ) (by linarith : 0 ≤ Z)
  have extra := mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hZ)
    (by linarith : 0 ≤ Z)
  linarith only [mul_le_mul_of_nonneg_right count hpLog.le, main, extra,
    mul_nonneg (by linarith : 0 ≤ Z) hZLog.le]

/-- The rough-number estimate of Section 3, including when `1` is the only rough number. -/
theorem roughUpTo_card_le (hZ : 1 ≤ Z) (hy : 2 ≤ y) :
    ((roughUpTo Z y).card : ℝ) - 1 ≤ 32 * Z / log y := by
  let p := ⌊y⌋₊ + 1
  have large : y < (p : ℝ) := by simpa [p] using Nat.lt_floor_add_one y
  have hp : 2 ≤ p := by exact_mod_cast (hy.trans large.le)
  have included : roughUpTo Z y ⊆ sifted Z p := by
    intro r hr
    exact mem_filter.mpr ⟨(mem_filter.mp hr).1, fun q hq divides =>
      (Nat.floor_lt' hq.ne_zero).mpr ((mem_roughUpTo.mp hr).2.gt hq divides)⟩
  have pos := Real.log_pos (by linarith : 1 < y)
  rw [le_div_iff₀ pos]
  rcases le_or_gt (p : ℝ) Z with fits | beyond
  · refine le_trans ?_ (sifted_card_mul_log hp fits)
    have le := Nat.cast_le (α := ℝ) |>.mpr (card_le_card included)
    exact mul_le_mul (by linarith) (Real.log_le_log (by linarith) large.le) pos.le
      (Nat.cast_nonneg _)
  · have sub : roughUpTo Z y ⊆ {1} := by
      intro r hr
      apply mem_singleton.mpr
      by_contra ne
      have bound := (mem_filter.mp (included hr)).2 _ (Nat.minFac_prime ne) (Nat.minFac_dvd r)
      have le := bound.trans (Nat.minFac_le (mem_roughUpTo.mp hr).2.pos)
      exact beyond.not_ge ((Nat.cast_le.mpr le).trans (mem_roughUpTo.mp hr).1)
    have le : ((roughUpTo Z y).card : ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card sub).trans (card_singleton 1).le
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) pos.le).trans (by linarith)

/-! ## Two elementary prime estimates

Write `A(p) = ∑_{q < p} log q / (q - 1)` and `V(p) = ∏_{q < p} (1 - 1/q)`,
both over primes. Counting multiples and using Chebyshev gives `A(p) ≤ log p + 5`.
Consequently `V(p) (A(p) - 5)` is nondecreasing. This gives the lower bound
on `V(p) log p` we need, without an asymptotic prime product formula.
-/

namespace DenseSieve

noncomputable def primeMean (p : ℕ) : ℝ :=
  ∑ q ∈ p.primesBelow, log q / ((q : ℝ) - 1)

noncomputable def primeWeight (p : ℕ) : ℝ :=
  ∏ q ∈ p.primesBelow, (1 - 1 / (q : ℝ))

private theorem log_multiples_le (n : ℕ) :
    (∑ p ∈ n.primesBelow, log p * (↑(n / p : ℕ) : ℝ)) ≤ (n : ℝ) * log n := by
  calc
    _ = ∑ p ∈ n.primesBelow, ∑ k ∈ Ioc 0 n, if p ∣ k then Λ p else 0 := by
      refine sum_congr rfl fun p hp => ?_
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul,
        ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesBelow hp), mul_comm]
    _ ≤ ∑ k ∈ Ioc 0 n, log k := by
      rw [sum_comm]
      refine sum_le_sum fun k hk => ?_
      rw [← sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
      exact sum_le_sum_of_subset_of_nonneg (fun p hp => Nat.mem_divisors.mpr
        ⟨(mem_filter.mp hp).2, (mem_Ioc.mp hk).1.ne'⟩)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ _k ∈ Ioc 0 n, log n := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨positive, le⟩ := mem_Ioc.mp hk
      exact Real.log_le_log (Nat.cast_pos.mpr positive) (Nat.cast_le.mpr le)
    _ = _ := by simp

private theorem prime_log_div_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primesBelow, log p / (p : ℝ)) ≤ log n + 3 := by
  have theta : (∑ p ∈ n.primesBelow, log p) ≤ 3 * (n : ℝ) := by
    calc
      _ ≤ Chebyshev.theta n := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => Real.log_natCast_nonneg p
        exact Nat.primesBelow_mono (Nat.le_succ n)
      _ ≤ log 4 * n := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
  calc
    _ ≤ ∑ p ∈ n.primesBelow, (log p * (↑(n / p : ℕ) : ℝ) + log p) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have positive := (Nat.prime_of_mem_primesBelow hp).pos
      have le : (n : ℝ) / p ≤ (↑(n / p : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr positive)]
        exact_mod_cast ((Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self (n / p))).le
      have h := mul_le_mul_of_nonneg_left le (Real.log_natCast_nonneg p)
      convert h using 1 <;> ring
    _ ≤ _ := by
      rw [sum_add_distrib]
      linarith [log_multiples_le n]

private theorem correction_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Ioc 1 n, (log i / ((i : ℝ) - 1) - log i / (i : ℝ))) +
      (log n + 2) / n ≤ 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn, Nat.cast_succ, add_sub_cancel_right, add_assoc]
    refine le_trans (add_le_add_right ?_ _) ih
    have one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have pos : (0 : ℝ) < n := by linarith
    have gap := log_gap (show 0 < (n : ℝ) + 1 by positivity) pos
    have shift := (unit_log_bounds pos).2.trans (one_div_le_one_div_of_le zero_lt_one one)
    field_simp
    linarith

theorem primeMean_le (n : ℕ) : primeMean n ≤ log n + 5 := by
  rcases n.eq_zero_or_pos with rfl | pos
  · simp [primeMean]
  have extra : (∑ i ∈ n.primesBelow, (log i / ((i : ℝ) - 1) - log i / (i : ℝ))) ≤ 2 := by
    calc
      _ ≤ ∑ i ∈ Ioc 1 n, (log i / ((i : ℝ) - 1) - log i / (i : ℝ)) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ ?_
        · exact fun i hi => mem_Ioc.mpr ⟨Nat.one_lt_of_mem_primesBelow hi,
            (Nat.lt_of_mem_primesBelow hi).le⟩
        · intro i hi _
          have big : (1 : ℝ) < i := by exact_mod_cast (mem_Ioc.mp hi).1
          exact sub_nonneg.mpr (div_le_div_of_nonneg_left (Real.log_natCast_nonneg i)
            (by linarith) (by linarith))
      _ ≤ _ := by
        have h : 0 ≤ (log n + 2) / n := by positivity [Real.log_natCast_nonneg n]
        linarith [correction_le pos]
  rw [sum_sub_distrib] at extra
  unfold primeMean
  linarith [prime_log_div_le pos]

private theorem factor_half (hp : p.Prime) : (1 : ℝ) / 2 ≤ 1 - 1 / (p : ℝ) := by
  have two : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) two]

theorem primeWeight_pos (n : ℕ) : 0 < primeWeight n := by
  refine prod_pos fun p hp => ?_
  exact lt_of_lt_of_le (by norm_num) (factor_half (Nat.prime_of_mem_primesBelow hp))

private theorem mean_succ (hp : p.Prime) :
    primeMean (p + 1) = log p / ((p : ℝ) - 1) + primeMean p := by
  rw [primeMean, Nat.primesBelow_succ, ite_eq_left hp, sum_insert (Nat.notMem_primesBelow p)]
  rfl

private theorem weight_succ (hp : p.Prime) :
    primeWeight (p + 1) = (1 - 1 / (p : ℝ)) * primeWeight p := by
  rw [primeWeight, Nat.primesBelow_succ, ite_eq_left hp, prod_insert (Nat.notMem_primesBelow p)]
  rfl

private theorem weight_log (n : ℕ) : -(2 : ℝ) * primeMean n ≤ log (primeWeight n) := by
  have hpos : ∀ p ∈ n.primesBelow, 0 < (1 - 1 / (p : ℝ)) := fun _ hp =>
    lt_of_lt_of_le (by norm_num) (factor_half (Nat.prime_of_mem_primesBelow hp))
  rw [primeWeight, Real.log_prod (fun p hp => (hpos p hp).ne'), primeMean, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have big : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesBelow hp
  have pos : (0 : ℝ) < p := by linarith
  have diff : (0 : ℝ) < p - 1 := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (hpos p hp))
  rw [show (1 : ℝ) - 1 / p = (p - 1) / (p : ℝ) by field_simp, inv_div]
  field_simp
  linarith [half_le_log big]

private theorem weight_half (n : ℕ) : primeWeight n / 2 ≤ primeWeight (n + 1) := by
  by_cases hp : n.Prime
  · rw [weight_succ hp]
    linarith [mul_le_mul_of_nonneg_right (factor_half hp) (primeWeight_pos n).le]
  · have same : primeWeight (n + 1) = primeWeight n := by
      simp [primeWeight, Nat.primesBelow_succ, hp]
    linarith [primeWeight_pos n]

private theorem weight_mean_step (n : ℕ) :
    primeWeight n * (primeMean n - 5) ≤ primeWeight (n + 1) * (primeMean (n + 1) - 5) := by
  by_cases hp : n.Prime
  · have big : (1 : ℝ) < n := by exact_mod_cast hp.one_lt
    have pos : (0 : ℝ) < n := by linarith
    have diff : (0 : ℝ) < n - 1 := by linarith
    rw [weight_succ hp, mean_succ hp]
    have eq : (1 - 1 / (n : ℝ)) * primeWeight n *
        (log n / ((n : ℝ) - 1) + primeMean n - 5) =
        primeWeight n * (primeMean n - 5) +
          primeWeight n / n * (log n + 5 - primeMean n) := by
      field_simp
      ring
    rw [eq]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (primeWeight_pos n).le pos.le)
      (sub_nonneg.mpr (primeMean_le n)))
  · simp [primeMean, primeWeight, Nat.primesBelow_succ, hp]

private theorem weight_mean_lower (n : ℕ) :
    exp (-12) / 2 ≤ primeWeight n * max 1 (primeMean n - 5) := by
  induction n with
  | zero =>
    have le : exp (-12) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    norm_num [primeMean, primeWeight]
    linarith
  | succ n ih =>
    rcases le_total 1 (primeMean n - 5) with large | small
    · rw [max_eq_right large] at ih
      exact (ih.trans (weight_mean_step n)).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (primeWeight_pos _).le)
    · have le : exp (-12) ≤ primeWeight n := by
        rw [← Real.log_le_log_iff (Real.exp_pos _) (primeWeight_pos _), Real.log_exp]
        linarith [weight_log n]
      exact (le_trans (by linarith : exp (-12) / 2 ≤ primeWeight n / 2)
          (weight_half n)).trans
        (le_mul_of_one_le_right (primeWeight_pos _).le (le_max_left _ _))

theorem primeWeight_log_lower (hp : 2 ≤ p) :
    1 ≤ 4 * exp 12 * primeWeight p * log p := by
  have big : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have upper : max 1 (primeMean p - 5) ≤ 2 * log p := by
    exact max_le (by linarith [half_le_log big]) (by linarith [primeMean_le p, half_le_log big])
  have le := (weight_mean_lower p).trans
    (mul_le_mul_of_nonneg_left upper (primeWeight_pos p).le)
  have h : exp (-12) ≤ 4 * (primeWeight p * log p) := by linarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)] at h
  linarith

/-! ## Stopping at the first sufficiently large prefix

Here is a direct proof of the required order bound. A node `(d,p)` records
the product of the factors taken so far and a lower bound for the next prime.
We can take any prime `q` in `[p,td]` and continue at `(dq,q)`. The second
coordinate is `q`, not `q+1`, so the tree treats repeated primes correctly.

The weight below is conserved when a prime is either taken or skipped.
At the first forbidden prime the discarded weight is nonnegative. At the
first node with `d ≥ Y`, the last prime satisfies `p² ≤ td`; hence the
parenthesized factor of the weight is at least `log Y / 2`.
-/

private noncomputable def potential (t : ℝ) (d p : ℕ) : ℝ :=
  primeWeight p / d * (log (t * d) + 6 - primeMean p)

private noncomputable def nextPrimes (t : ℝ) (d p : ℕ) : Finset ℕ :=
  (Ico p (⌊t * d⌋₊ + 1)).filter Nat.Prime

private theorem potential_step (ht : 2 ≤ t) (hd : 0 < d) (q : ℕ) :
    (if q.Prime then potential t (d * q) q else 0) =
      potential t d q - potential t d (q + 1) := by
  by_cases hp : q.Prime
  · have big : (1 : ℝ) < q := by exact_mod_cast hp.one_lt
    have pos : (0 : ℝ) < q := by linarith
    have diff : (0 : ℝ) < q - 1 := by linarith
    have tpos : 0 < t := by linarith
    have dpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [ite_eq_left hp]
    unfold potential
    rw [Nat.cast_mul, ← mul_assoc t, Real.log_mul (by positivity : t * d ≠ 0) pos.ne',
      weight_succ hp, mean_succ hp]
    field_simp
    ring
  · simp [potential, primeMean, primeWeight, Nat.primesBelow_succ, hp]

private theorem potential_end_nonneg (ht : 2 ≤ t) (hd : 0 < d) :
    0 ≤ potential t d (⌊t * d⌋₊ + 1) := by
  have one : 1 ≤ t * d := one_le_mul_of_one_le_of_one_le
    (by linarith) (Nat.one_le_cast.mpr hd)
  have pos : 0 < t * d := by linarith
  have le : ((⌊t * d⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (t * d) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le pos.le]
  have logLe := Real.log_le_log (by positivity) le
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) pos.ne'] at logLe
  apply mul_nonneg (div_nonneg (primeWeight_pos _).le (Nat.cast_nonneg _))
  linarith [primeMean_le (⌊t * d⌋₊ + 1),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem sum_potential_le (ht : 2 ≤ t) (hd : 0 < d) (fits : (p : ℝ) ≤ t * d) :
    (∑ q ∈ nextPrimes t d p, potential t (d * q) q) ≤ potential t d p := by
  have le := (Nat.le_floor fits).trans (Nat.le_succ _)
  rw [nextPrimes, sum_filter]
  calc
    _ = -∑ q ∈ Ico p (⌊t * d⌋₊ + 1), (potential t d (q + 1) - potential t d q) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun q _ => ?_
      rw [neg_sub]
      exact potential_step ht hd q
    _ ≤ _ := by
      rw [sum_Ico_sub _ le, neg_sub]
      exact sub_le_self _ (potential_end_nonneg ht hd)

private theorem terminal_bound {Y : ℝ} (ht : 2 ≤ t) (hY : t ≤ Y)
    (hd : 0 < d) (hp : 2 ≤ p) (large : Y ≤ d)
    (square : (p : ℝ) ^ 2 ≤ t * d) (room : (d : ℝ) * p ≤ Z) :
    ((sifted (Z / d) p).card : ℝ) * log Y ≤
      256 * exp 12 * Z * potential t d p := by
  have dpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have ppos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have fits : (p : ℝ) ≤ Z / d := (le_div_iff₀ dpos).mpr ((mul_comm _ _).le.trans room)
  have hZ : 0 ≤ Z := (mul_pos dpos ppos).le.trans room
  have nonneg := Real.log_nonneg (by linarith : 1 ≤ Y)
  have hlog := Real.log_le_log (pow_pos ppos 2) square
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have le : Y ≤ t * d := large.trans (le_mul_of_one_le_left dpos.le (by linarith))
  have gain : log Y ≤ 2 * (log (t * d) + 6 - primeMean p) := by
    linarith [primeMean_le p, Real.log_le_log (by linarith) le]
  have weight := primeWeight_pos p
  calc
    _ ≤ ((sifted (Z / d) p).card : ℝ) * log Y * (4 * exp 12 * primeWeight p * log p) :=
      le_mul_of_one_le_right (by positivity) (primeWeight_log_lower hp)
    _ = ((sifted (Z / d) p).card : ℝ) * log p * (4 * exp 12 * primeWeight p) * log Y := by ring
    _ ≤ 32 * (Z / d) * (4 * exp 12 * primeWeight p) *
        (2 * (log (t * d) + 6 - primeMean p)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (sifted_card_mul_log hp fits) (by positivity))
        gain nonneg (by positivity)
    _ = _ := by unfold potential; ring

end DenseSieve

/-- Integers up to `Z` with a `t`-dense divisor of size at least `Y`. -/
noncomputable def denseDivisorAtLeast (Z Y t : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊Z⌋₊).filter fun m => ∃ w : ℕ, w ∣ m ∧ TDense t w ∧ Y ≤ w

namespace DenseSieve

variable {Y : ℝ}

private noncomputable def branch (Z Y t : ℝ) (d p : ℕ) : Finset ℕ :=
  (denseDivisorAtLeast Z Y t).filter fun m =>
    ∃ r : ℕ, m = d * r ∧ ∀ q : ℕ, q.Prime → q ∣ r → p ≤ q

private theorem branch_le_sifted (Z Y t : ℝ) (hd : 0 < d) (p : ℕ) :
    (branch Z Y t d p).card ≤ (sifted (Z / d) p).card := by
  refine le_trans (card_le_card ?_)
    (card_image_le (s := sifted (Z / d) p) (f := (d * ·)))
  intro m member
  obtain ⟨entry, r, split, rough⟩ := mem_filter.mp member
  obtain ⟨pos, le⟩ := mem_Ioc.mp (mem_filter.mp entry).1
  have rpos := Nat.pos_of_dvd_of_pos (show r ∣ m from ⟨d, split.trans (mul_comm _ _)⟩) pos
  refine mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_Ioc.mpr ⟨rpos, Nat.le_floor ?_⟩, rough⟩,
    split.symm⟩
  rw [le_div_iff₀ (Nat.cast_pos.mpr hd), mul_comm, ← Nat.cast_mul, ← split]
  exact (Nat.le_floor_iff' pos.ne').mp le

private theorem branch_subset (Z : ℝ) (ht : 2 ≤ t) (hd : 0 < d) (small : (d : ℝ) < Y)
    (p : ℕ) :
    branch Z Y t d p ⊆ (nextPrimes t d p).biUnion fun q => branch Z Y t (d * q) q := by
  intro m member
  obtain ⟨entry, r, split, rough⟩ := mem_filter.mp member
  obtain ⟨record, w, divides, dense, big⟩ := mem_filter.mp entry
  have pos := (mem_Ioc.mp record).1
  have rpos := Nat.pos_of_dvd_of_pos (show r ∣ m from ⟨d, split.trans (mul_comm _ _)⟩) pos
  have extend : ¬Rough (t * d) r := by
    intro stop
    have le := Nat.le_of_dvd hd (dense.dvd_of_rough ht hd stop (split ▸ divides))
    exact small.not_ge (big.trans (Nat.cast_le.mpr le))
  have ne : r ≠ 1 := fun eq => extend (eq.symm ▸ rough_one _)
  have prime := Nat.minFac_prime ne
  have fits : (r.minFac : ℝ) ≤ t * d := by
    by_contra! beyond
    exact extend ⟨rpos, fun hq h => beyond.trans_le
      (Nat.cast_le.mpr (Nat.minFac_le_of_dvd hq.two_le h))⟩
  have lower := rough _ prime (Nat.minFac_dvd r)
  have next : r.minFac ∈ nextPrimes t d p :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨lower, Nat.lt_succ_of_le (Nat.le_floor fits)⟩, prime⟩
  obtain ⟨s, rest⟩ := Nat.minFac_dvd r
  refine mem_biUnion.mpr ⟨r.minFac, next, mem_filter.mpr ⟨entry, s, ?_, ?_⟩⟩
  · exact split.trans ((congrArg (d * ·) rest).trans (mul_assoc _ _ _).symm)
  · exact fun q hq h =>
      Nat.minFac_le_of_dvd hq.two_le (h.trans ⟨r.minFac, rest.trans (mul_comm _ _)⟩)

private theorem child_bounds {q : ℕ} (ht : 2 ≤ t) (hY : t ≤ Y) (hZ : Y ^ 5 ≤ Z)
    (small : (d : ℝ) < Y) (prime : q.Prime) (fits : (q : ℝ) ≤ t * d) :
    (q : ℝ) ≤ t * ((d * q : ℕ) : ℝ) ∧ (q : ℝ) ^ 2 ≤ t * ((d * q : ℕ) : ℝ) ∧
      ((d * q : ℕ) : ℝ) * q ≤ Z := by
  rw [Nat.cast_mul]
  have tpos : 0 < t := by linarith
  have Ypos : 0 < Y := by linarith
  have sq : (q : ℝ) ^ 2 ≤ t * (d * (q : ℝ)) := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right fits (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr prime.one_le
  refine ⟨(le_self_pow₀ one (by decide : (2 : ℕ) ≠ 0)).trans sq, sq, ?_⟩
  have le := fits.trans (mul_le_mul hY small.le (Nat.cast_nonneg _) Ypos.le)
  calc
    _ ≤ Y * (Y * Y) * (Y * Y) :=
      mul_le_mul (mul_le_mul small.le le (Nat.cast_nonneg _) Ypos.le) le
        (Nat.cast_nonneg _) (by positivity)
    _ = Y ^ 5 := by ring
    _ ≤ Z := hZ

private theorem branch_bound (ht : 2 ≤ t) (hY : t ≤ Y) (hZ : Y ^ 5 ≤ Z)
    (d p : ℕ) (hd : 0 < d) (hp : 2 ≤ p) (fits : (p : ℝ) ≤ t * d)
    (terminal : Y ≤ d → (p : ℝ) ^ 2 ≤ t * d ∧ (d : ℝ) * p ≤ Z) :
    ((branch Z Y t d p).card : ℝ) * log Y ≤ 256 * exp 12 * Z * potential t d p := by
  have nonneg := Real.log_nonneg (by linarith : 1 ≤ Y)
  rcases le_or_gt Y (d : ℝ) with large | small
  · obtain ⟨square, room⟩ := terminal large
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (branch_le_sifted Z Y t hd p))
      nonneg).trans (terminal_bound ht hY hd hp large square room)
  · have count := (card_le_card (branch_subset Z ht hd small p)).trans card_biUnion_le
    have zpos : 0 < Z := lt_of_lt_of_le (pow_pos (by linarith) _) hZ
    calc
      _ ≤ (↑(∑ q ∈ nextPrimes t d p, (branch Z Y t (d * q) q).card) : ℝ) * log Y :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) nonneg
      _ = ∑ q ∈ nextPrimes t d p, ((branch Z Y t (d * q) q).card : ℝ) * log Y := by
        rw [Nat.cast_sum, sum_mul]
      _ ≤ ∑ q ∈ nextPrimes t d p, 256 * exp 12 * Z * potential t (d * q) q := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨bounds, prime⟩ := mem_filter.mp hq
        have le := (Nat.le_floor_iff' prime.ne_zero).mp
          (Nat.le_of_lt_succ (mem_Ico.mp bounds).2)
        obtain ⟨next, rest⟩ := child_bounds ht hY hZ small prime le
        have grow : d < d * q := by simpa using Nat.mul_lt_mul_of_pos_left prime.one_lt hd
        exact branch_bound ht hY hZ (d * q) q (Nat.mul_pos hd prime.pos) prime.two_le next
          (fun _ => rest)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_potential_le ht hd fits) (by positivity)
termination_by ⌊Y⌋₊ + 1 - d
decreasing_by
  have bound := Nat.le_floor small.le
  omega

/-- A large divisor estimate with a fixed *absolute* lower cutoff, before passing
to the complementary factor condition of Lemma 3. -/
theorem denseDivisorAtLeast_card_mul_log (ht : 2 ≤ t) (hY : t ≤ Y) (hZ : Y ^ 5 ≤ Z) :
    ((denseDivisorAtLeast Z Y t).card : ℝ) * log Y ≤ 3328 * exp 12 * Z * log t := by
  have root : denseDivisorAtLeast Z Y t ⊆ branch Z Y t 1 2 := by
    intro m member
    exact mem_filter.mpr ⟨member, m, (one_mul m).symm, fun _ hq _ => hq.two_le⟩
  have bound := branch_bound ht hY hZ 1 2 Nat.one_pos le_rfl (by simpa using ht)
    (fun large => by norm_num at large; linarith)
  have zero : 0 ≤ 256 * exp 12 * Z := by
    have zpos := lt_of_lt_of_le (pow_pos (by linarith : 0 < Y) _) hZ
    positivity
  have cost : potential t 1 2 ≤ 13 * log t := by
    simp [potential, primeWeight, primeMean]
    linarith [half_le_log ht]
  calc
    _ ≤ ((branch Z Y t 1 2).card : ℝ) * log Y :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card root))
        (Real.log_nonneg (by linarith))
    _ ≤ 256 * exp 12 * Z * (13 * log t) := bound.trans (mul_le_mul_of_nonneg_left cost zero)
    _ = _ := by ring

end DenseSieve

/-! ## The uniform bound of Lemma 3

Set `Y = max(1,Z/R)^(1/5)`. When `t ≥ Y` the trivial bound suffices. Otherwise
`Z = R Y^5`. Numbers with witness smaller than `Y` are at most `RY`; the rest
are in the root branch of the tree above. The fifth power ensures room for the
rough-number estimate at every terminal node.
-/

private theorem largeDenseDivisors_le_cutoff {Y : ℝ} (hR : 1 ≤ R) (hY : 1 ≤ Y) :
    ((largeDenseDivisors Z R t).card : ℝ) ≤
      R * Y + (denseDivisorAtLeast Z Y t).card := by
  have cover : largeDenseDivisors Z R t ⊆ Ioc 0 ⌊R * Y⌋₊ ∪ denseDivisorAtLeast Z Y t := by
    intro m member
    obtain ⟨positive, upper, d, divides, dense, small⟩ := mem_largeDenseDivisors.mp member
    rcases le_or_gt Y (d : ℝ) with large | tiny
    · exact mem_union.mpr (Or.inr (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨positive, Nat.le_floor upper⟩, d, divides, dense, large⟩))
    · refine mem_union.mpr (Or.inl (mem_Ioc.mpr ⟨positive, Nat.le_floor ?_⟩))
      have le := mul_le_mul small tiny.le (Nat.cast_nonneg _) (by linarith : 0 ≤ R)
      rwa [← Nat.cast_mul, Nat.div_mul_cancel divides] at le
  have count := (card_le_card cover).trans (card_union_le _ _)
  rw [Nat.card_Ioc, Nat.sub_zero] at count
  have nonneg : 0 ≤ R * Y := mul_nonneg (by linarith) (by linarith)
  exact (Nat.cast_le.mpr count).trans (by
    rw [Nat.cast_add]
    exact add_le_add_left (Nat.floor_le nonneg) _)

private theorem largeDenseDivisors_le_of_pow {Y : ℝ} (hR : 1 ≤ R) (ht : 2 ≤ t)
    (hY : t ≤ Y) (eq : R * Y ^ 5 = Z) :
    ((largeDenseDivisors Z R t).card : ℝ) * log Y ≤ (2 + 3328 * exp 12) * Z * log t := by
  have one : 1 ≤ Y := by linarith
  have hpos : 0 < Y := by linarith
  have hZ : Y ^ 5 ≤ Z := eq ▸ le_mul_of_one_le_left (by positivity) hR
  have tiny : R * Y * log Y ≤ Z := calc
    _ ≤ R * Y * Y := mul_le_mul_of_nonneg_left (Real.log_le_self hpos.le)
      (mul_nonneg (by linarith) hpos.le)
    _ = R * Y ^ 2 := by ring
    _ ≤ R * Y ^ 5 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by decide))
      (by linarith)
    _ = _ := eq
  have small : R * Y * log Y ≤ 2 * Z * log t := by
    have zpos : 0 < Z := lt_of_lt_of_le (by positivity) hZ
    linarith only [tiny, mul_le_mul_of_nonneg_left (half_le_log ht) zpos.le]
  have large := DenseSieve.denseDivisorAtLeast_card_mul_log ht hY hZ
  have cover := mul_le_mul_of_nonneg_right
    (largeDenseDivisors_le_cutoff (Z := Z) (t := t) hR one) (Real.log_nonneg one)
  linarith only [cover, small, large]

/-- An explicit absolute constant, not optimized. -/
noncomputable def densePrefixConstant : ℝ := 6 * (2 + 3328 * exp 12)

theorem densePrefixConstant_pos : 0 < densePrefixConstant := by
  unfold densePrefixConstant
  positivity

/-- Lemma 3 for all real `Z,R ≥ 1`, `t ≥ 2`. Neither dense- nor rough-number
estimates occur among the hypotheses. -/
theorem largeDenseDivisors_card_le (hZ : 1 ≤ Z) (hR : 1 ≤ R) (ht : 2 ≤ t) :
    ((largeDenseDivisors Z R t).card : ℝ) ≤
      densePrefixConstant * Z * log t / log (t * max 1 (Z / R)) := by
  let M := max 1 (Z / R)
  let Y := exp (log M / 5)
  have mpos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have ypos : 0 < Y := Real.exp_pos _
  have pow : Y ^ 5 = M := by
    rw [show Y = exp (log M / 5) from rfl, ← Real.exp_nat_mul]
    norm_num
    rw [show 5 * (log M / 5) = log M by ring, Real.exp_log mpos]
  have tpos : 0 < t := by linarith
  have logpos := Real.log_pos (by linarith : 1 < t)
  have denom : 0 < log (t * M) := Real.log_pos <|
    (by linarith : 1 < t).trans_le (le_mul_of_one_le_right tpos.le (le_max_left _ _))
  have logs : log (t * M) = log t + 5 * log Y := by
    rw [Real.log_mul tpos.ne' mpos.ne', ← pow, Real.log_pow]
    norm_num
  rw [le_div_iff₀ denom, logs]
  rcases le_or_gt Y t with small | large
  · have sub : largeDenseDivisors Z R t ⊆ Ioc 0 ⌊Z⌋₊ := filter_subset _ _
    have count : ((largeDenseDivisors Z R t).card : ℝ) ≤ Z := by
      have le := card_le_card sub
      rw [Nat.card_Ioc, Nat.sub_zero] at le
      exact (Nat.cast_le.mpr le).trans (Nat.floor_le (by linarith))
    have k : 6 ≤ densePrefixConstant := by
      unfold densePrefixConstant
      linarith [Real.exp_pos 12]
    calc
      _ ≤ ((largeDenseDivisors Z R t).card : ℝ) * (6 * log t) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_le_log ypos small]) (Nat.cast_nonneg _)
      _ ≤ Z * (6 * log t) := mul_le_mul_of_nonneg_right count (by positivity)
      _ = 6 * Z * log t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k (by linarith)) logpos.le
  · have big : 1 < M := pow ▸ one_lt_pow₀ (by linarith : 1 < Y) (by decide : (5 : ℕ) ≠ 0)
    have eq : M = Z / R := max_eq_right (by
      by_contra! lt
      exact big.ne (max_eq_left lt.le).symm)
    have scale : R * Y ^ 5 = Z := by
      rw [pow, eq, mul_div_cancel₀ _ (by linarith : R ≠ 0)]
    have count := largeDenseDivisors_le_of_pow hR ht large.le scale
    have logs' := Real.log_le_log tpos large.le
    calc
      _ ≤ ((largeDenseDivisors Z R t).card : ℝ) * (6 * log Y) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = 6 * (((largeDenseDivisors Z R t).card : ℝ) * log Y) := by ring
      _ ≤ 6 * ((2 + 3328 * exp 12) * Z * log t) := mul_le_mul_of_nonneg_left count (by norm_num)
      _ = _ := by unfold densePrefixConstant; ring

/-- The uniform dense-number upper estimate used in Section 3 follows by setting `R = 1`. -/
theorem denseUpTo_card_le (hZ : 1 ≤ Z) (ht : 2 ≤ t) :
    ((denseUpTo Z t).card : ℝ) ≤ densePrefixConstant * Z * log t / log (Z * t) := by
  have included : denseUpTo Z t ⊆ largeDenseDivisors Z 1 t := by
    intro m member
    obtain ⟨le, dense⟩ := mem_denseUpTo.mp member
    exact mem_largeDenseDivisors.mpr
      ⟨dense.pos, le, m, dvd_rfl, dense, by simp [Nat.div_self dense.pos]⟩
  have bound := largeDenseDivisors_card_le hZ le_rfl ht
  rw [div_one, max_eq_right hZ, mul_comm t Z] at bound
  exact (Nat.cast_le.mpr (card_le_card included)).trans bound

/-! ## Counting multiples in Section 4 -/

noncomputable def denseMultipleConstant (C : ℝ) : ℝ :=
  densePrefixConstant * (2 * log C + 2)

theorem denseMultipleConstant_pos {C : ℝ} (hC : 4 ≤ C) : 0 < denseMultipleConstant C := by
  have pos := Real.log_pos (by linarith : 1 < C)
  exact mul_pos densePrefixConstant_pos (by linarith)

/-- Specialize Lemma 3 to `Z = X/q`, `R = 2H`, `t = Cq²`. The bound also covers
`q > X`, when the set on the left is empty. -/
theorem largeDenseDivisors_card_le_for_q {X H C : ℝ} {q : ℕ} (hH : 1 ≤ H) (hX : H ≤ X)
    (hC : 4 ≤ C) (hq : 0 < q) :
    ((largeDenseDivisors (X / q) (2 * H) (C * (q : ℝ) ^ 2)).card : ℝ) ≤
      denseMultipleConstant C * (X / log (2 * X / H)) * (log (2 * q) / q) := by
  have hpos : 0 < H := by linarith
  have xpos : 0 < X := by linarith
  have cpos : 0 < C := by linarith
  have one : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have qpos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have two : 2 ≤ 2 * (q : ℝ) := by linarith
  have main : 1 < 2 * X / H := (lt_div_iff₀ hpos).mpr (by linarith)
  have logpos := Real.log_pos main
  have cLog := Real.log_pos (by linarith : 1 < C)
  have qLog := Real.log_pos (by linarith : 1 < 2 * (q : ℝ))
  rcases le_or_gt 1 (X / q) with nonempty | small
  · have tLower : 2 ≤ C * (q : ℝ) ^ 2 :=
      (show 2 ≤ C by linarith).trans (le_mul_of_one_le_right cpos.le (one_le_pow₀ one))
    have le : 2 * X / H ≤ C * (q : ℝ) ^ 2 * max 1 (X / q / (2 * H)) := calc
      _ = 4 * (X / (2 * H)) := by ring
      _ ≤ C * q * (X / (2 * H)) := mul_le_mul_of_nonneg_right
        (hC.trans (le_mul_of_one_le_right cpos.le one)) (by positivity)
      _ = C * (q : ℝ) ^ 2 * (X / q / (2 * H)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have lower := Real.log_le_log (by positivity) le
    have upper : log (C * (q : ℝ) ^ 2) ≤ (2 * log C + 2) * log (2 * q) := by
      rw [Real.log_mul cpos.ne' (by positivity), Real.log_pow, Nat.cast_ofNat]
      have leLog := Real.log_le_log qpos (show (q : ℝ) ≤ 2 * q by linarith)
      linarith [mul_le_mul_of_nonneg_left (half_le_log two) cLog.le]
    have kpos := densePrefixConstant_pos
    have tLog := Real.log_pos (by linarith : 1 < C * (q : ℝ) ^ 2)
    refine (largeDenseDivisors_card_le nonempty (by linarith : 1 ≤ 2 * H) tLower).trans ?_
    calc
      _ ≤ densePrefixConstant * (X / q) * log (C * (q : ℝ) ^ 2) / log (2 * X / H) :=
        div_le_div_of_nonneg_left (by positivity) logpos lower
      _ ≤ densePrefixConstant * (X / q) * ((2 * log C + 2) * log (2 * q)) / log (2 * X / H) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left upper (by positivity)) logpos.le
      _ = _ := by unfold denseMultipleConstant; ring
  · have empty : largeDenseDivisors (X / q) (2 * H) (C * (q : ℝ) ^ 2) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n member
      obtain ⟨pos, bound, _⟩ := mem_largeDenseDivisors.mp member
      exact small.not_ge ((Nat.one_le_cast.mpr pos).trans bound)
    rw [empty, card_empty, Nat.cast_zero]
    exact (mul_pos (mul_pos (denseMultipleConstant_pos hC) (div_pos xpos logpos))
      (div_pos qLog qpos)).le

/-- A finite union bound for the cluster argument. Each witness must include
`q ∣ n`; the `1/q` saving comes from counting the quotients, not all integers. -/
theorem card_le_dense_multiple_sum {X H C : ℝ} {s Q : Finset ℕ}
    (hH : 1 ≤ H) (hX : H ≤ X) (hC : 4 ≤ C) (positive : ∀ q ∈ Q, 0 < q)
    (sub : s ⊆ Ioc 0 ⌊X⌋₊)
    (cover : ∀ n ∈ s, ∃ q ∈ Q, q ∣ n ∧
      ∃ u v : ℕ, n = u * v ∧ TDense (C * q) u ∧ (v : ℝ) ≤ 2 * H) :
    (s.card : ℝ) ≤ denseMultipleConstant C * (X / log (2 * X / H)) *
      ∑ q ∈ Q, log (2 * q) / (q : ℝ) := by
  let quotients (q : ℕ) := largeDenseDivisors (X / q) (2 * H) (C * (q : ℝ) ^ 2)
  have included : s ⊆ Q.biUnion (fun q => (quotients q).image (q * ·)) := by
    intro n hn
    obtain ⟨q, member, divides, u, v, split, dense, small⟩ := cover n hn
    obtain ⟨pos, bound⟩ := mem_Ioc.mp (sub hn)
    have le := (Nat.le_floor_iff' pos.ne').mp bound
    have one : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr (positive q member)
    have tLower : 2 ≤ C * q := (show 2 ≤ C by linarith).trans
      (le_mul_of_one_le_right (by linarith) one)
    refine mem_biUnion.mpr ⟨q, member, mem_image.mpr ⟨n / q, ?_, Nat.mul_div_cancel' divides⟩⟩
    have vpos := Nat.pos_of_dvd_of_pos (show v ∣ n from ⟨u, split.trans (mul_comm _ _)⟩) pos
    rw [split] at divides le ⊢
    have witness := mem_largeDenseDivisors_div tLower dense vpos small le divides
    rwa [mul_assoc C, ← sq] at witness
  have count := ((card_le_card included).trans card_biUnion_le).trans
    (sum_le_sum fun q _ => card_image_le (s := quotients q) (f := (q * ·)))
  refine (Nat.cast_le.mpr count).trans ?_
  rw [Nat.cast_sum, mul_sum]
  exact sum_le_sum fun q hq => largeDenseDivisors_card_le_for_q hH hX hC (positive q hq)

/-! ## Dyadic clusters

For a finite count up to `N`, it suffices to use blocks `1 ≤ j ≤ N`. We bound the
sum for this larger set of possible products *uniformly* in `N`. The actual choice
uses three distinct primes in the highest crowded block. For the upper bound on
the number of possible products we may even allow repeated primes.
-/

namespace DenseSieve

variable {j n q N : ℕ}

private theorem cover_sum {s a b : Finset ℕ} {f : ℕ → ℝ}
    (positive : ∀ n, 0 ≤ f n) (sub : s ⊆ a ∪ b) :
    (∑ n ∈ s, f n) ≤ (∑ n ∈ a, f n) + ∑ n ∈ b, f n := by
  rw [← sum_union_inter]
  exact (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => positive i)).trans
    (le_add_of_nonneg_right (sum_nonneg fun i _ => positive i))

private theorem blocks_sum (blocks : ℕ → Finset ℕ) (I : Finset ℕ) {f : ℕ → ℝ}
    (positive : ∀ n, 0 ≤ f n) :
    (∑ n ∈ I.biUnion blocks, f n) ≤ ∑ i ∈ I, ∑ n ∈ blocks i, f n := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (cover_sum positive Subset.rfl).trans (add_le_add_right ih _)

def dyadicPrimes (j : ℕ) : Finset ℕ :=
  (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime

def clusterBlock (j : ℕ) : Finset ℕ :=
  (dyadicPrimes j ×ˢ dyadicPrimes j ×ˢ dyadicPrimes j).image fun x => x.1 * x.2.1 * x.2.2

def clusterSet (N : ℕ) : Finset ℕ := {1} ∪ (Ioc 0 N).biUnion clusterBlock

def factorBlock (n j : ℕ) : Finset ℕ := (dyadicPrimes j).filter (· ∣ n)

def SparseAbove (n q : ℕ) : Prop :=
  ∀ j : ℕ, q < 2 ^ (j + 1) → (factorBlock n j).card ≤ 2

private theorem dyadic_size (hj : 0 < j) :
    ((dyadicPrimes j).card : ℝ) ≤ 12 * (2 : ℝ) ^ j / j := by
  have jpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  rw [le_div_iff₀ jpos]
  have bound : ((dyadicPrimes j).card : ℝ) * ((j : ℝ) / 2) ≤ 6 * (2 : ℝ) ^ j := calc
    _ = ∑ _p ∈ dyadicPrimes j, (j : ℝ) / 2 := by simp
    _ ≤ ∑ p ∈ dyadicPrimes j, log p := by
      refine sum_le_sum fun p hp => ?_
      have le := (mem_Ico.mp (mem_filter.mp hp).1).1
      have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ j)
        (show (2 : ℝ) ^ j ≤ p by exact_mod_cast le)
      rw [Real.log_pow] at h
      linarith [mul_le_mul_of_nonneg_left (half_le_log (le_refl 2)) jpos.le]
    _ ≤ Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => Real.log_natCast_nonneg p
      intro p hp
      obtain ⟨interval, prime⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨(mem_Ico.mp interval).2.le, prime⟩
    _ ≤ log 4 * ((2 ^ (j + 1) : ℕ) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ _ := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      have le : log 4 ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ (2 : ℝ) ^ j)]
  linarith

private theorem cluster_bounds (member : q ∈ clusterBlock j) :
    (2 ^ j) ^ 3 ≤ q ∧ q ≤ (2 ^ (j + 1)) ^ 3 := by
  obtain ⟨⟨a, b, c⟩, record, rfl⟩ := mem_image.mp member
  obtain ⟨ha, hbc⟩ := mem_product.mp record
  obtain ⟨hb, hc⟩ := mem_product.mp hbc
  obtain ⟨la, ua⟩ := mem_Ico.mp (mem_filter.mp ha).1
  obtain ⟨lb, ub⟩ := mem_Ico.mp (mem_filter.mp hb).1
  obtain ⟨lc, uc⟩ := mem_Ico.mp (mem_filter.mp hc).1
  rw [pow_three, pow_three, ← mul_assoc (2 ^ j), ← mul_assoc (2 ^ (j + 1))]
  exact ⟨Nat.mul_le_mul (Nat.mul_le_mul la lb) lc,
    Nat.mul_le_mul (Nat.mul_le_mul ua.le ub.le) uc.le⟩

theorem clusterSet_pos (q : ℕ) (member : q ∈ clusterSet N) : 0 < q := by
  rcases mem_union.mp member with one | block
  · exact (mem_singleton.mp one).symm ▸ Nat.one_pos
  obtain ⟨j, _, entry⟩ := mem_biUnion.mp block
  exact lt_of_lt_of_le (by positivity) (cluster_bounds entry).1

private theorem cluster_term (hj : 0 < j) (member : q ∈ clusterBlock j) :
    log (2 * q) / (q : ℝ) ≤ 7 * j / ((2 : ℝ) ^ j) ^ 3 := by
  obtain ⟨lower, upper⟩ := cluster_bounds member
  have low : ((2 : ℝ) ^ j) ^ 3 ≤ q := by exact_mod_cast lower
  have high : (q : ℝ) ≤ ((2 : ℝ) ^ (j + 1)) ^ 3 := by exact_mod_cast upper
  have qpos : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) low
  have one : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
  have le : log (2 * q) ≤ 7 * j := by
    have h := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left high
      (by norm_num : (0 : ℝ) ≤ 2))
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (by positivity : ((2 : ℝ) ^ (j + 1)) ^ 3 ≠ 0), Real.log_pow,
      Real.log_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
    have logTwo : log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_left logTwo (Nat.cast_nonneg j)]
  exact (div_le_div_of_nonneg_right le qpos.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) low)

private theorem clusterBlock_sum (hj : 0 < j) :
    (∑ q ∈ clusterBlock j, log (2 * q) / (q : ℝ)) ≤ 12096 * (1 / (j : ℝ) ^ 2) := by
  have count : (clusterBlock j).card ≤ (dyadicPrimes j).card ^ 3 := by
    apply card_image_le.trans
    rw [card_product, card_product, pow_three]
  have jpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have count' : ((clusterBlock j).card : ℝ) ≤ (12 * (2 : ℝ) ^ j / j) ^ 3 := by
    have le : ((clusterBlock j).card : ℝ) ≤ ((dyadicPrimes j).card : ℝ) ^ 3 := by
      exact_mod_cast count
    exact le.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (dyadic_size hj) _)
  calc
    _ ≤ ((clusterBlock j).card : ℝ) * (7 * j / ((2 : ℝ) ^ j) ^ 3) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun _ member => cluster_term hj member
    _ ≤ (12 * (2 : ℝ) ^ j / j) ^ 3 * (7 * j / ((2 : ℝ) ^ j) ^ 3) :=
      mul_le_mul_of_nonneg_right count' (by positivity)
    _ = _ := by field_simp; ring

private theorem inv_square_sum (N : ℕ) :
    (∑ j ∈ Ioc 0 N, 1 / (j : ℝ) ^ 2) + 2 / ((N : ℝ) + 1) ≤ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), Nat.cast_succ, add_assoc]
    refine le_trans (add_le_add_right ?_ _) ih
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The convergent triple estimate of Section 4 in the finite form needed for counting. -/
theorem clusterSet_weight_le (N : ℕ) :
    (∑ q ∈ clusterSet N, log (2 * q) / (q : ℝ)) ≤ 24193 := by
  have positive : ∀ q : ℕ, 0 ≤ log (2 * q) / (q : ℝ) := by
    intro q
    exact div_nonneg (by simpa using Real.log_natCast_nonneg (2 * q)) (Nat.cast_nonneg _)
  have le : (∑ j ∈ Ioc 0 N, 1 / (j : ℝ) ^ 2) ≤ 2 :=
    (le_add_of_nonneg_right (by positivity)).trans (inv_square_sum N)
  unfold clusterSet
  refine (cover_sum positive Subset.rfl).trans ?_
  have blocks := blocks_sum clusterBlock (Ioc 0 N) positive
  rw [sum_singleton, Nat.cast_one, mul_one, div_one]
  calc
    _ ≤ log 2 + ∑ j ∈ Ioc 0 N, 12096 * (1 / (j : ℝ) ^ 2) :=
      add_le_add_right (blocks.trans (sum_le_sum fun _ hj => clusterBlock_sum (mem_Ioc.mp hj).1)) _
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem crowded_index (hn : 0 < n) (le : n ≤ N)
    (many : 2 < (factorBlock n j).card) : j ∈ Ioc 0 N := by
  obtain ⟨a, ha⟩ := card_pos.mp ((by decide : 0 < 2).trans many)
  obtain ⟨block, divides⟩ := mem_filter.mp ha
  obtain ⟨interval, prime⟩ := mem_filter.mp block
  obtain ⟨lower, upper⟩ := mem_Ico.mp interval
  have big := prime.two_le
  have pos : 0 < j := by
    by_contra! small
    have zero : j = 0 := by omega
    rw [zero] at upper
    norm_num at upper
    omega
  exact mem_Ioc.mpr ⟨pos, Nat.lt_two_pow_self.le.trans
    (lower.trans ((Nat.le_of_dvd hn divides).trans le))⟩

private theorem crowded_product (many : 2 < (factorBlock n j).card) :
    ∃ q ∈ clusterBlock j, q ∣ n ∧ 2 ^ (j + 1) ≤ q := by
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.mp many
  obtain ⟨ia, da⟩ := mem_filter.mp ha
  obtain ⟨ib, db⟩ := mem_filter.mp hb
  obtain ⟨ic, dc⟩ := mem_filter.mp hc
  obtain ⟨bounds, pa⟩ := mem_filter.mp ia
  have pb := (mem_filter.mp ib).2
  have pc := (mem_filter.mp ic).2
  refine ⟨a * b * c, mem_image.mpr ⟨(a, b, c), mem_product.mpr
    ⟨ia, mem_product.mpr ⟨ib, ic⟩⟩, rfl⟩, ?_, ?_⟩
  · have first := ((Nat.coprime_primes pa pb).mpr ab).mul_dvd_of_dvd_of_dvd da db
    have coprime := ((Nat.coprime_primes pa pc).mpr ac).mul_left
      ((Nat.coprime_primes pb pc).mpr bc)
    exact coprime.mul_dvd_of_dvd_of_dvd first dc
  · rw [pow_succ]
    exact (Nat.mul_le_mul (mem_Ico.mp bounds).1 pb.two_le).trans
      (Nat.le_mul_of_pos_right _ pc.pos)

/-- A divisor in the finite cluster set leaves at most two primes per higher block. -/
theorem exists_sparse_cluster (hn : 0 < n) (le : n ≤ N) :
    ∃ q ∈ clusterSet N, q ∣ n ∧ SparseAbove n q := by
  let crowded := (Ioc 0 N).filter fun j => 2 < (factorBlock n j).card
  have entry : ∀ i : ℕ, 2 < (factorBlock n i).card → i ∈ crowded :=
    fun _ many => mem_filter.mpr ⟨crowded_index hn le many, many⟩
  by_cases any : crowded.Nonempty
  · obtain ⟨j, hj, maximal⟩ := exists_max_image crowded id any
    obtain ⟨bounds, many⟩ := mem_filter.mp hj
    obtain ⟨q, block, divides, high⟩ := crowded_product many
    refine ⟨q, mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨j, bounds, block⟩)), divides, ?_⟩
    intro i above
    by_contra! large
    have earlier : i ≤ j := maximal i (entry i large)
    exact above.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.succ_le_succ earlier)).trans high)
  · refine ⟨1, mem_union.mpr (Or.inl (mem_singleton_self _)), one_dvd n, ?_⟩
    intro i _
    exact le_of_not_gt fun many => any ⟨i, entry i many⟩

private theorem dyadic_tail (j N : ℕ) :
    (∑ i ∈ Ico j N, 2 / (2 : ℝ) ^ i) ≤ 4 / (2 : ℝ) ^ j := by
  rcases le_or_gt j N with le | lt
  · calc
      _ = -∑ i ∈ Ico j N, (4 / (2 : ℝ) ^ (i + 1) - 4 / (2 : ℝ) ^ i) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [pow_succ]
        field_simp
        ring
      _ ≤ _ := by
        rw [sum_Ico_sub (fun i => 4 / (2 : ℝ) ^ i) le, neg_sub]
        exact sub_le_self _ (by positivity)
  · rw [Ico_eq_empty_of_le lt.le, sum_empty]
    positivity

theorem SparseAbove.tail_le (sparse : SparseAbove n q) (large : q < p) :
    (∑ l ∈ n.primeFactors with p ≤ l, 1 / (l : ℝ)) ≤ 8 / (p : ℝ) := by
  let start := Nat.log 2 p
  have pos := Nat.zero_lt_of_lt large
  have upper : p < 2 ^ (start + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have cover : n.primeFactors.filter (p ≤ ·) ⊆
      (Ico start (n + 1)).biUnion (factorBlock n) := by
    intro l hl
    obtain ⟨member, le⟩ := mem_filter.mp hl
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp member
    refine mem_biUnion.mpr ⟨Nat.log 2 l, mem_Ico.mpr ⟨Nat.log_mono_right le, ?_⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 prime.ne_zero,
        Nat.lt_pow_succ_log_self (by decide) l⟩, prime⟩, divides⟩⟩
    exact Nat.lt_succ_of_le ((Nat.log_le_self _ _).trans (Nat.le_of_mem_primeFactors member))
  calc
    _ ≤ ∑ l ∈ (Ico start (n + 1)).biUnion (factorBlock n), 1 / (l : ℝ) :=
      sum_le_sum_of_subset_of_nonneg cover fun _ _ _ => by positivity
    _ ≤ ∑ i ∈ Ico start (n + 1), ∑ l ∈ factorBlock n i, 1 / (l : ℝ) :=
      blocks_sum _ _ fun _ => by positivity
    _ ≤ ∑ i ∈ Ico start (n + 1), 2 / (2 : ℝ) ^ i := by
      refine sum_le_sum fun i hi => ?_
      have higher := Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.succ_le_succ (mem_Ico.mp hi).1)
      have few := sparse i ((large.trans upper).trans_le higher)
      calc
        _ ≤ ∑ _l ∈ factorBlock n i, 1 / (2 : ℝ) ^ i := by
          refine sum_le_sum fun l hl => one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast (mem_Ico.mp (mem_filter.mp (mem_filter.mp hl).1).1).1
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, mul_one_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast few) (by positivity)
    _ ≤ 4 / (2 : ℝ) ^ start := dyadic_tail _ _
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr pos)]
      have h : (p : ℝ) < 2 ^ (start + 1) := by exact_mod_cast upper
      rw [pow_succ] at h
      linarith

/-! ## The nonmultiples of a complementary factor

It is convenient to sum reciprocals of complementary divisors. In a set of divisors
closed under division by `p`, the multiples of `p` carry at most `1/p` of the mass.
For primes up to `k` this gives the telescoping bound `k`. For primes above `16q`,
the tail estimate accounts for at most half of the total mass.
-/

private noncomputable def mass (s : Finset ℕ) : ℝ := ∑ d ∈ s, 1 / (d : ℝ)

private theorem mass_nonneg (s : Finset ℕ) : 0 ≤ mass s :=
  sum_nonneg fun _ _ => by positivity

private theorem mass_mono {s t : Finset ℕ} (sub : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity

private theorem mass_cover {s a b : Finset ℕ} (sub : s ⊆ a ∪ b) :
    mass s ≤ mass a + mass b := cover_sum (fun _ => by positivity) sub

private theorem mass_multiples {s : Finset ℕ} (p : ℕ)
    (closed : ∀ d ∈ s, p ∣ d → d / p ∈ s) :
    mass (s.filter (p ∣ ·)) ≤ 1 / (p : ℝ) * mass s := by
  unfold mass
  rw [mul_sum]
  refine sum_le_sum_of_injOn (fun d => d / p) ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro a ha b hb same
    exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
      ((congrArg (· * p) same).trans (Nat.div_mul_cancel (mem_filter.mp hb).2))
  · intro k member
    obtain ⟨d, hd, rfl⟩ := mem_image.mp member
    exact closed d (mem_filter.mp hd).1 (mem_filter.mp hd).2
  · intro d hd
    rw [one_div, one_div, one_div, ← mul_inv, ← Nat.cast_mul,
      Nat.mul_div_cancel' (mem_filter.mp hd).2]

private def smallFactors (n k : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => ∀ p ∈ d.primeFactors, p ≤ k

private theorem smallFactors_mass (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    mass (smallFactors n k) ≤ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have sub : smallFactors n 1 ⊆ {1} := by
      intro d member
      obtain ⟨hd, small⟩ := mem_filter.mp member
      apply mem_singleton.mpr
      by_contra ne
      obtain ⟨p, prime, divides⟩ := Nat.exists_prime_and_dvd ne
      exact prime.one_lt.not_ge (small p (Nat.mem_primeFactors.mpr
        ⟨prime, divides, (Nat.pos_of_mem_divisors hd).ne'⟩))
    exact (mass_mono sub).trans (by simp [mass])
  | succ k hk ih =>
    let s := smallFactors n (k + 1)
    have cover : s ⊆ smallFactors n k ∪ s.filter (k + 1 ∣ ·) := by
      intro d member
      by_cases divides : k + 1 ∣ d
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨member, divides⟩))
      obtain ⟨hd, small⟩ := mem_filter.mp member
      refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨hd, ?_⟩))
      intro p hp
      have le := small p hp
      have ne : p ≠ k + 1 := fun eq => divides (eq ▸ Nat.dvd_of_mem_primeFactors hp)
      omega
    have closed : ∀ d ∈ s, k + 1 ∣ d → d / (k + 1) ∈ s := by
      intro d member divides
      obtain ⟨hd, small⟩ := mem_filter.mp member
      have dvd := Nat.div_dvd_of_dvd divides
      obtain ⟨divisor, ne⟩ := Nat.mem_divisors.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd.trans divisor, ne⟩,
        fun p hp => small p (Nat.primeFactors_mono dvd (Nat.pos_of_mem_divisors hd).ne' hp)⟩
    have le := (mass_cover cover).trans (add_le_add ih (mass_multiples _ closed))
    change mass s ≤ ((k + 1 : ℕ) : ℝ)
    rw [Nat.cast_succ] at le ⊢
    have pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have scale := mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (k : ℝ) + 1)
    rw [mul_add, show ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1) * mass s) = mass s by
      field_simp] at scale
    apply le_of_mul_le_mul_left _ pos
    linarith

private theorem mass_prime_union (n : ℕ) (P : Finset ℕ) :
    mass (P.biUnion fun p => n.divisors.filter (p ∣ ·)) ≤ mass P * mass n.divisors := by
  have bound := blocks_sum (fun p => n.divisors.filter (p ∣ ·)) P
    (f := fun d => 1 / (d : ℝ)) (fun _ => by positivity)
  refine bound.trans ?_
  rw [mass, sum_mul]
  refine sum_le_sum fun p _ => mass_multiples p ?_
  intro d hd divides
  obtain ⟨divisor, ne⟩ := Nat.mem_divisors.mp hd
  exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd divides).trans divisor, ne⟩

theorem SparseAbove.reciprocal_divisors_le (sparse : SparseAbove n q) (hq : 0 < q) :
    (∑ d ∈ n.divisors, 1 / (d : ℝ)) ≤ 32 * q := by
  let k := 16 * q
  let P := n.primeFactors.filter (k + 1 ≤ ·)
  have big : 16 ≤ k := Nat.le_mul_of_pos_right _ hq
  have cutoff : q < k + 1 := by unfold k; omega
  have tail : mass P ≤ 1 / 2 := by
    refine (sparse.tail_le cutoff).trans ?_
    have le : (16 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast big.trans (Nat.le_succ k)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have cover : n.divisors ⊆ smallFactors n k ∪
      P.biUnion (fun p => n.divisors.filter (p ∣ ·)) := by
    intro d hd
    by_cases small : ∀ p ∈ d.primeFactors, p ≤ k
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hd, small⟩))
    push Not at small
    obtain ⟨p, member, large⟩ := small
    obtain ⟨divides, ne⟩ := Nat.mem_divisors.mp hd
    have included : p ∈ P :=
      mem_filter.mpr ⟨Nat.primeFactors_mono divides ne member, large⟩
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨p, included,
      mem_filter.mpr ⟨hd, Nat.dvd_of_mem_primeFactors member⟩⟩))
  have low := smallFactors_mass n (by omega : 1 ≤ k)
  have high := (mass_prime_union n P).trans
    (mul_le_mul_of_nonneg_right tail (mass_nonneg _))
  have le := (mass_cover cover).trans (add_le_add low high)
  change mass n.divisors ≤ 32 * q
  rw [show (k : ℝ) = 16 * q by simp [k]] at le
  linarith

/-- If `v` does not divide a divisor `n/d`, then `d` shares a prime with `v`.
This union bound avoids any estimate for a product of Euler factors. -/
theorem outsideSum_le_reciprocal {v : ℕ} (hn : 0 < n) (divides : v ∣ n) :
    (outsideSum n v : ℝ) ≤ (n : ℝ) * ((∑ p ∈ v.primeFactors, 1 / (p : ℝ)) *
      ∑ d ∈ n.divisors, 1 / (d : ℝ)) := by
  let missing := n.divisors.filter fun d => ¬v ∣ n / d
  have cover : missing ⊆ v.primeFactors.biUnion (fun p => n.divisors.filter (p ∣ ·)) := by
    intro d member
    obtain ⟨hd, fails⟩ := mem_filter.mp member
    by_contra absent
    have coprime : v.Coprime d := by
      refine Nat.coprime_of_dvd fun p prime divisor common => absent (mem_biUnion.mpr ?_)
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨prime, divisor, (Nat.pos_of_dvd_of_pos divides hn).ne'⟩,
        mem_filter.mpr ⟨hd, common⟩⟩
    apply fails
    apply coprime.dvd_of_dvd_mul_left
    rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  have eq : (outsideSum n v : ℝ) = (n : ℝ) * mass missing := by
    rw [outsideSum, Nat.cast_sum, sum_filter,
      ← Nat.sum_div_divisors n (fun d => if ¬v ∣ d then (d : ℝ) else 0)]
    unfold mass missing
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have pos := Nat.pos_of_mem_divisors hd
    rw [mul_ite, mul_zero, mul_one_div, Nat.cast_div (Nat.dvd_of_mem_divisors hd)
      (Nat.cast_ne_zero.mpr pos.ne')]
  rw [eq]
  exact mul_le_mul_of_nonneg_left ((mass_mono cover).trans (mass_prime_union n v.primeFactors))
    (Nat.cast_nonneg _)

theorem SparseAbove.prime_growth {H : ℝ} {u v : ℕ} (sparse : SparseAbove n q)
    (hn : 0 < n) (hq : 0 < q) (split : n = u * v) (hH : 1 ≤ H)
    (wide : 2 * H < v) (blocked : (v : ℝ) ≤ H + outsideSum n v) :
    (v.minFac : ℝ) ≤ 512 * q * u := by
  have upos := Nat.pos_of_dvd_of_pos (show u ∣ n from ⟨v, split⟩) hn
  have divides : v ∣ n := ⟨u, split.trans (mul_comm _ _)⟩
  have vpos : 0 < (v : ℝ) := by linarith
  rcases le_or_gt v.minFac q with small | large
  · have le : (v.minFac : ℝ) ≤ q := Nat.cast_le.mpr small
    exact (le.trans (by linarith : (q : ℝ) ≤ 512 * q)).trans
      (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr upos))
  have tail : (∑ p ∈ v.primeFactors, 1 / (p : ℝ)) ≤ 8 / (v.minFac : ℝ) := by
    refine le_trans ?_ (sparse.tail_le large)
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro p hp
    exact mem_filter.mpr ⟨Nat.primeFactors_mono divides hn.ne' hp,
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
        (Nat.dvd_of_mem_primeFactors hp)⟩
  have upper := (outsideSum_le_reciprocal hn divides).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul tail (sparse.reciprocal_divisors_le hq)
      (mass_nonneg _) (by positivity)) (Nat.cast_nonneg _))
  have lower : (v : ℝ) / 2 < outsideSum n v := by linarith
  have inequality := lower.trans_le upper
  rw [split, Nat.cast_mul] at inequality
  have ppos : (0 : ℝ) < v.minFac := Nat.cast_pos.mpr (Nat.minFac_pos _)
  have cancel : (v : ℝ) * v.minFac < (v : ℝ) * (512 * q * u) := calc
    _ = (v : ℝ) / 2 * (2 * v.minFac) := by ring
    _ < (u * (v : ℝ) * (8 / v.minFac * (32 * q))) * (2 * v.minFac) :=
      mul_lt_mul_of_pos_right inequality (by positivity)
    _ = _ := by field_simp; ring
  exact (lt_of_mul_lt_mul_left cancel vpos.le).le

end DenseSieve

/-! ## The separation bound of Lemma 4 -/

/-- The complement of the existence of an ordered separating split. The universal
prime order enforces complete powers, and includes both endpoint splits. -/
def NoSeparatingSplit (H : ℝ) (n : ℕ) : Prop :=
  ∀ u v : ℕ, n = u * v →
    (∀ p : ℕ, p.Prime → p ∣ u → ∀ q : ℕ, q.Prime → q ∣ v → p < q) →
    (v : ℝ) ≤ H + outsideSum n v

/-- The set counted by `E(X,H)`. -/
noncomputable def noSeparatingSplitUpTo (X H : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊X⌋₊).filter (NoSeparatingSplit H)

theorem NoSeparatingSplit.dense_prefix {n N : ℕ} {H : ℝ} (blocked : NoSeparatingSplit H n)
    (hn : 0 < n) (le : n ≤ N) (hH : 1 ≤ H) :
    ∃ q ∈ DenseSieve.clusterSet N, q ∣ n ∧
      ∃ u v : ℕ, IsDensePrefix (512 * q) n u v ∧ (v : ℝ) ≤ 2 * H := by
  obtain ⟨q, member, divides, sparse⟩ := DenseSieve.exists_sparse_cluster hn le
  have pos := DenseSieve.clusterSet_pos q member
  have one : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr pos
  refine ⟨q, member, divides, exists_densePrefix_of_growth hn (by linarith) (by linarith) ?_⟩
  intro u v split order wide
  exact sparse.prime_growth hn pos split hH wide (blocked u v split order)

noncomputable def separationConstant : ℝ := denseMultipleConstant 512 * 24193

theorem separationConstant_pos : 0 < separationConstant :=
  mul_pos (denseMultipleConstant_pos (by norm_num)) (by norm_num)

/-- Lemma 4, uniformly in real `1 ≤ H ≤ X`, with a single absolute constant. -/
theorem noSeparatingSplitUpTo_card_le {X H : ℝ} (hH : 1 ≤ H) (hX : H ≤ X) :
    ((noSeparatingSplitUpTo X H).card : ℝ) ≤ separationConstant * X / log (2 * X / H) := by
  have sub : noSeparatingSplitUpTo X H ⊆ Ioc 0 ⌊X⌋₊ := filter_subset _ _
  have cover : ∀ n ∈ noSeparatingSplitUpTo X H, ∃ q ∈ DenseSieve.clusterSet ⌊X⌋₊, q ∣ n ∧
      ∃ u v : ℕ, n = u * v ∧ TDense (512 * q) u ∧ (v : ℝ) ≤ 2 * H := by
    intro n member
    obtain ⟨interval, blocked⟩ := mem_filter.mp member
    obtain ⟨positive, le⟩ := mem_Ioc.mp interval
    obtain ⟨q, record, divides, u, v, h, small⟩ := blocked.dense_prefix positive le hH
    exact ⟨q, record, divides, u, v, h.product, h.dense, small⟩
  have bound := card_le_dense_multiple_sum hH hX (by norm_num : (4 : ℝ) ≤ 512)
    DenseSieve.clusterSet_pos sub cover
  have pos : 1 < 2 * X / H := (lt_div_iff₀ (by linarith : 0 < H)).mpr (by linarith)
  have factor : 0 ≤ denseMultipleConstant 512 * (X / log (2 * X / H)) :=
    mul_nonneg (denseMultipleConstant_pos (by norm_num)).le
      (div_nonneg (by linarith) (Real.log_pos pos).le)
  refine bound.trans ((mul_le_mul_of_nonneg_left
    (DenseSieve.clusterSet_weight_le ⌊X⌋₊) factor).trans ?_)
  exact le_of_eq (by unfold separationConstant; ring)

#print axioms tDense_iff_primePrefix
#print axioms TDense.mul_prime_pow
#print axioms TDense.induction_prime_powers
#print axioms IsDensePrefix.dvd
#print axioms IsDensePrefix.primePrefix_eq
#print axioms IsDensePrefix.unique
#print axioms existsUnique_densePrefix
#print axioms exists_densePrefix_of_growth
#print axioms largeDenseDivisors_card_eq
#print axioms mem_largeDenseDivisors_div
#print axioms roughUpTo_card_le
#print axioms DenseSieve.primeMean_le
#print axioms DenseSieve.primeWeight_log_lower
#print axioms DenseSieve.denseDivisorAtLeast_card_mul_log
#print axioms largeDenseDivisors_card_le
#print axioms denseUpTo_card_le
#print axioms largeDenseDivisors_card_le_for_q
#print axioms card_le_dense_multiple_sum
#print axioms DenseSieve.clusterSet_weight_le
#print axioms DenseSieve.exists_sparse_cluster
#print axioms DenseSieve.SparseAbove.tail_le
#print axioms DenseSieve.SparseAbove.reciprocal_divisors_le
#print axioms DenseSieve.outsideSum_le_reciprocal
#print axioms DenseSieve.SparseAbove.prime_growth
#print axioms NoSeparatingSplit.dense_prefix
#print axioms noSeparatingSplitUpTo_card_le

end Sidep.ShiftedDivisors
