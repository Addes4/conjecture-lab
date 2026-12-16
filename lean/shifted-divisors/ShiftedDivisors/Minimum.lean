module

public import ShiftedDivisors
import ShiftedDivisors.Minimum.Certificate

/-!
Why is 1,824,795 the *first* odd abundant exception?

Build the prime factorization from the left. At a prefix `m` the remaining
factor `r` has no prime factor below `p`. A bound on `r` limits the number
of factors it can still have, so an upper bound on the divisor sum often
rules out the entire branch. At an abundant leaf it is cheaper to specify
which proper divisors to omit than which ones to use: the omitted sum is
`σ(n) - 2*n + 1`. For instance, at 945 we can omit 27, 3 and 1.

`Minimum/Certificate.lean` supplies a tree of proposed cuts, factors and
witnesses. `Tree.sound` works for *any* such tree. The last step checks
the concrete tree by kernel reduction; no list of abundant numbers is
assumed complete.
-/

namespace Sidep.ShiftedDivisors
namespace Minimum

open Finset

@[expose] public def total (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

/-- The nonmultiples of `p` are unchanged, even when `p ∣ m`. -/
theorem outside_mul {m p : ℕ} (prime : p.Prime) :
    outsideSum (m * p) p = outsideSum m p := by
  unfold outsideSum
  congr 1
  ext d
  constructor
  · intro member
    obtain ⟨inside, notDivisible⟩ := mem_filter.mp member
    obtain ⟨divides, positive⟩ := Nat.mem_divisors.mp inside
    have coprime := (prime.coprime_iff_not_dvd.mpr notDivisible).symm
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨coprime.dvd_of_dvd_mul_right divides,
      (Nat.mul_ne_zero_iff.mp positive).1⟩, notDivisible⟩
  · intro member
    obtain ⟨inside, notDivisible⟩ := mem_filter.mp member
    obtain ⟨divides, positive⟩ := Nat.mem_divisors.mp inside
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans divides (Nat.dvd_mul_right _ _),
      Nat.mul_ne_zero positive prime.ne_zero⟩, notDivisible⟩

theorem total_mul {m p : ℕ} (prime : p.Prime) :
    total (m * p) = total m * p + outsideSum m p := by
  have multiples : (m * p).divisors.filter (fun d => p ∣ d) =
      m.divisors.image (fun d => d * p) := by
    ext d
    constructor
    · intro member
      obtain ⟨inside, divides⟩ := mem_filter.mp member
      obtain ⟨a, rfl⟩ := divides
      obtain ⟨divides, positive⟩ := Nat.mem_divisors.mp inside
      rw [Nat.mul_comm p a] at divides ⊢
      exact mem_image.mpr ⟨a, Nat.mem_divisors.mpr
        ⟨(Nat.mul_dvd_mul_iff_right prime.pos).mp divides, (Nat.mul_ne_zero_iff.mp positive).1⟩,
        rfl⟩
    · intro member
      obtain ⟨a, inside, rfl⟩ := mem_image.mp member
      obtain ⟨divides, positive⟩ := Nat.mem_divisors.mp inside
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right divides p,
        Nat.mul_ne_zero positive prime.ne_zero⟩, Nat.dvd_mul_left _ _⟩
  rw [← outside_mul (m := m) prime]
  unfold total outsideSum
  rw [← sum_filter_add_sum_filter_not (m * p).divisors (fun d => p ∣ d) (fun d => d),
    multiples, sum_image (fun _ _ _ _ h => Nat.mul_right_cancel prime.pos h), sum_mul]

theorem total_mul_le {m p : ℕ} (prime : p.Prime) :
    total (m * p) ≤ total m * (p + 1) := by
  rw [total_mul prime, Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset _ _)) _

/-- Each extracted prime `q ≥ p` costs at most a factor `(p+1)/p`
in the ratio of divisor sum to number. The size condition permits at
most `k` extractions, counting repetitions. No coprimality is required. -/
public theorem rough_bound {m p r : ℕ} (k : ℕ) (positive : 0 < r)
    (rough : r = 1 ∨ p ≤ r.minFac) (small : r < p ^ (k + 1)) :
    total (m * r) * p ^ k ≤ total m * r * (p + 1) ^ k := by
  induction k generalizing r with
  | zero =>
    rw [pow_one] at small
    have one := rough.resolve_right (not_le.mpr ((Nat.minFac_le positive).trans_lt small))
    simp [one]
  | succ k ih =>
    by_cases one : r = 1
    · rw [one, Nat.mul_one, Nat.mul_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
    have low := rough.resolve_left one
    have prime := Nat.minFac_prime one
    obtain ⟨u, factor⟩ := Nat.minFac_dvd r
    have divides : u ∣ r := ⟨r.minFac, by rw [Nat.mul_comm u, ← factor]⟩
    have pos : 0 < u := Nat.pos_of_dvd_of_pos divides positive
    have next : u = 1 ∨ p ≤ u.minFac := Nat.le_minFac.mpr fun q hq dq =>
      Nat.le_minFac.mp rough q hq (dvd_trans dq divides)
    have bound : u < p ^ (k + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := p)
      rw [← pow_succ']
      exact (Nat.mul_le_mul_right u low).trans_lt (factor ▸ small)
    have step : total (m * r) ≤ total (m * u) * (r.minFac + 1) := by
      have eq : m * r = m * u * r.minFac := by
        rw [Nat.mul_assoc, Nat.mul_comm u, ← factor]
      rw [eq]
      exact total_mul_le prime
    have ratio : (r.minFac + 1) * p ≤ r.minFac * (p + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    calc
      _ ≤ (total (m * u) * (r.minFac + 1)) * p ^ (k + 1) := Nat.mul_le_mul_right _ step
      _ = (total (m * u) * p ^ k) * ((r.minFac + 1) * p) := by rw [pow_succ]; ac_rfl
      _ ≤ (total m * u * (p + 1) ^ k) * (r.minFac * (p + 1)) :=
        Nat.mul_le_mul (ih pos next bound) ratio
      _ = total m * r * (p + 1) ^ (k + 1) := by
        conv_rhs => rw [factor, pow_succ]
        ac_rfl

/- One base-2^20 digit per omitted divisor, largest first, reading from
the least significant digit. Strict descent proves distinctness. Running
out of digits or fuel cannot certify a nonzero sum. -/
def omissions (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, left, code => (left == 0) && (code == 0)
  | fuel + 1, high, left, code =>
    if code == 0 then left == 0 else
      let d := code % 0x100000
      decide (d < high) && ((n % d == 0) && (decide (d ≤ left) &&
        omissions n fuel d (left - d) (code / 0x100000)))

theorem omissions_sound {n fuel high left code : ℕ}
    (checked : omissions n fuel high left code = true) :
    ∃ chosen : Finset ℕ, (∀ d ∈ chosen, d ∣ n ∧ d < high) ∧ ∑ d ∈ chosen, d = left := by
  induction fuel generalizing high left code with
  | zero =>
    simp only [omissions, Bool.and_eq_true, beq_iff_eq] at checked
    exact ⟨∅, by simp, by simp [checked.1]⟩
  | succ fuel ih =>
    simp only [omissions] at checked
    split at checked
    · exact ⟨∅, by simp, by simp [beq_iff_eq.mp checked]⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
    obtain ⟨below, divides, fits, tail⟩ := checked
    obtain ⟨chosen, valid, sum⟩ := ih tail
    let d := code % 0x100000
    have fresh : d ∉ chosen := fun h => (Nat.lt_irrefl d) (valid d h).2
    refine ⟨insert d chosen, ?_, ?_⟩
    · intro divisor member
      rcases mem_insert.mp member with rfl | old
      · exact ⟨Nat.dvd_of_mod_eq_zero divides, below⟩
      · exact ⟨(valid _ old).1, (valid _ old).2.trans below⟩
    · rw [sum_insert fresh, sum]
      exact Nat.add_sub_of_le fits

def leaf (n value code : ℕ) : Bool :=
  decide (value ≤ 2 * n) || omissions n 13 n (value - 2 * n + 1) code

theorem leaf_sound {n value code : ℕ} (exactSum : total n = value)
    (abundant : 2 * n < total n) (checked : leaf n value code = true) :
    representable n (n - 1) := by
  simp only [leaf, Bool.or_eq_true, decide_eq_true_eq] at checked
  obtain ⟨chosen, valid, sum⟩ := omissions_sound (checked.resolve_left (by omega))
  have proper : chosen ⊆ n.properDivisors := fun _ h => Nat.mem_properDivisors.mpr (valid _ h)
  refine ⟨n.properDivisors \ chosen, sdiff_subset.trans Nat.properDivisors_subset_divisors, ?_⟩
  have split := sum_sdiff (f := fun d => d) proper
  have all : total n = (∑ d ∈ n.properDivisors, d) + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  omega

/- `s` is the divisor sum of the prefix `m`. When the candidate `p` is
prime, `t` records the part not divisible by `p`. After a repeat it stays
fixed; when advancing to a larger prime it resets to `s`. -/
structure State (m s t p : ℕ) : Prop where
  lower : 2 < p
  odd : Odd p
  sum : total m = s
  outside : p.Prime → outsideSum m p = t
  smooth : ∀ q : ℕ, q.Prime → p < q → ¬ q ∣ m

theorem State.advance {m s t p : ℕ} (state : State m s t p) : State m s s (p + 2) := by
  have low := state.lower
  refine ⟨by omega, ?_, state.sum, ?_, fun q prime large => state.smooth q prime (by omega)⟩
  · have odd := Nat.odd_iff.mp state.odd
    rw [Nat.odd_iff]
    omega
  · intro prime
    have avoid := state.smooth _ prime (by omega)
    have missing : ∀ d ∈ m.divisors, ¬ (p + 2) ∣ d :=
      fun _ hd div => avoid (dvd_trans div (Nat.dvd_of_mem_divisors hd))
    unfold outsideSum
    rw [filter_true_of_mem missing]
    exact state.sum

theorem State.extend {m s t p : ℕ} (state : State m s t p) (prime : p.Prime) :
    State (m * p) (s * p + t) t p := by
  refine ⟨state.lower, state.odd, ?_, fun _ => (outside_mul prime).trans (state.outside prime), ?_⟩
  · rw [total_mul prime, state.sum, state.outside prime]
  · intro q hq large divides
    exact (hq.dvd_mul.mp divides).elim (state.smooth _ hq large)
      (fun d => large.not_ge (Nat.le_of_dvd prime.pos d))

abbrev limit : ℕ := 1824795

/-- Only nontrivial suffixes remain. The prefix itself is tested by its parent. -/
def Covered (m p : ℕ) : Prop :=
  ∀ r : ℕ, 1 < r → p ≤ r.minFac → m * r < limit → 2 * (m * r) < total (m * r) →
    representable (m * r) (m * r - 1)

def cut (m s p k : ℕ) : Bool :=
  decide (limit ≤ m * p ^ (k + 1)) &&
    ((k == 0) || decide (s * (p + 1) ^ k ≤ 2 * m * p ^ k))

theorem cut_sound {m s t p k : ℕ} (state : State m s t p)
    (checked : cut m s p k = true) : Covered m p := by
  intro r more low below abundant
  simp only [cut, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
  have small := Nat.lt_of_mul_lt_mul_left (below.trans_le checked.1)
  have pos : 0 < r := by omega
  rcases checked.2 with zero | bound
  · rw [zero, pow_one] at small
    exact False.elim (small.not_ge (low.trans (Nat.minFac_le pos)))
  · have upper : total (m * r) * p ^ k ≤ 2 * (m * r) * p ^ k := calc
      _ ≤ total m * r * (p + 1) ^ k := rough_bound k pos (.inr low) small
      _ = s * (p + 1) ^ k * r := by rw [state.sum]; ac_rfl
      _ ≤ 2 * m * p ^ k * r := Nat.mul_le_mul_right r bound
      _ = _ := by ac_rfl
    have positive : 0 < p := Nat.lt_trans (by decide) state.lower
    exact False.elim (abundant.not_ge (Nat.le_of_mul_le_mul_right upper (Nat.pow_pos positive)))

theorem State.gap {m s t p r : ℕ} (state : State m s t p) (more : 1 < r)
    (low : p ≤ r.minFac) (different : p ≠ r.minFac) : p + 2 ≤ r.minFac := by
  have lower := state.lower
  have odd := Nat.odd_iff.mp state.odd
  have prime := Nat.minFac_prime more.ne'
  have nextOdd := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  omega

theorem split_sound {m s t p code : ℕ} (state : State m s t p)
    (checked : leaf (m * p) (s * p + t) code = true)
    (child : p.Prime → Covered (m * p) p) (rest : Covered m (p + 2)) :
    Covered m p := by
  intro r more low below abundant
  by_cases current : p = r.minFac
  · have prime : p.Prime := current.symm ▸ Nat.minFac_prime more.ne'
    obtain ⟨u, factor⟩ : p ∣ r := current.symm ▸ Nat.minFac_dvd r
    have eq : m * r = m * p * u := by rw [factor, Nat.mul_assoc]
    rw [eq] at below abundant ⊢
    by_cases one : u = 1
    · rw [one, Nat.mul_one] at abundant ⊢
      exact leaf_sound (state.extend prime).sum abundant checked
    · have divides : u ∣ r := ⟨p, by rw [Nat.mul_comm u, ← factor]⟩
      have pos := Nat.pos_of_dvd_of_pos divides (show 0 < r by omega)
      have next : p ≤ u.minFac := low.trans (Nat.minFac_le_of_dvd
        (Nat.minFac_prime one).two_le (dvd_trans (Nat.minFac_dvd u) divides))
      exact child prime u (by omega) next below abundant
  · exact rest r more (state.gap more low current) below abundant

/-- `stop k` gives a bound on the remaining number of factors.
`skip d` supplies a proper factor of a composite candidate. `take` tests
the new prefix and requires both continuations: same prime or larger. -/
def Tree.check : Tree → ℕ → ℕ → ℕ → ℕ → Bool
  | .stop k, m, s, _, p => cut m s p k
  | .skip d rest, m, s, _, p =>
    (decide (2 ≤ d) && (decide (d < p) && (p % d == 0))) && rest.check m s s (p + 2)
  | .take code child rest, m, s, t, p =>
    let n := m * p
    let value := s * p + t
    leaf n value code && (child.check n value t p && rest.check m s s (p + 2))

theorem Tree.sound {m s t p : ℕ} {tree : Tree} (state : State m s t p)
    (checked : tree.check m s t p = true) : Covered m p := by
  induction tree generalizing m s t p with
  | stop k => exact cut_sound state checked
  | skip d rest ih =>
    simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
    obtain ⟨⟨two, small, divides⟩, tail⟩ := checked
    intro r more low below abundant
    have different : p ≠ r.minFac := by
      intro eq
      have prime : p.Prime := eq.symm ▸ Nat.minFac_prime more.ne'
      exact (Nat.prime_def_lt'.mp prime).2 d two small (Nat.dvd_of_mod_eq_zero divides)
    exact ih state.advance tail r more (state.gap more low different) below abundant
  | take code child rest left right =>
    simp only [Tree.check, Bool.and_eq_true] at checked
    exact split_sound state checked.1 (fun prime => left (state.extend prime) checked.2.1)
      (right state.advance checked.2.2)

theorem from_root {tree : Tree} (checked : tree.check 1 1 1 3 = true)
    {n : ℕ} (below : n < limit) (abundant : oddAbundant n) : representable n (n - 1) := by
  have initial : State 1 1 1 3 :=
    ⟨by decide, by decide, by decide +kernel, fun _ => by decide +kernel,
      fun _ prime _ => prime.not_dvd_one⟩
  obtain ⟨odd, large⟩ := abundant
  change 2 * n < total n at large
  have one : n ≠ 1 := fun eq => by simp [eq, total] at large
  have more : 1 < n := by
    have := Nat.odd_iff.mp odd
    omega
  have low : 3 ≤ n.minFac := by
    have two := (Nat.minFac_prime one).two_le
    have different : n.minFac ≠ 2 := fun eq =>
      (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (eq ▸ Nat.minFac_dvd n))
    omega
  simpa using Tree.sound initial checked n more low (by simpa using below) (by simpa using large)

theorem root_checked : Certificate.root.check 1 1 1 3 = true := by decide +kernel

end Minimum

/-- Every smaller odd abundant integer represents its predecessor. -/
public theorem minimum (n : ℕ) (below : n < 1824795) (abundant : oddAbundant n) :
    representable n (n - 1) :=
  Minimum.from_root Minimum.root_checked below abundant

/-- Together with the explicit obstruction at `945 * 1931`, this proves minimality. -/
public theorem least_counterexample :
    IsLeast {n : ℕ | oddAbundant n ∧ ¬ representable n (n - 1)} 1824795 := by
  refine ⟨counterexample, ?_⟩
  rintro n ⟨abundant, missing⟩
  exact le_of_not_gt (fun below => missing (minimum n below abundant))

#print axioms Minimum.rough_bound
#print axioms minimum
#print axioms least_counterexample

end Sidep.ShiftedDivisors
