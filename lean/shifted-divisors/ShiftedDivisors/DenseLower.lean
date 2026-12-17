module

public import ShiftedDivisors.Dense
public import ShiftedDivisors.Mertens
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lower count for dense integers avoiding the primes through seven

We stop the ordered prime-factor tree when its product reaches a threshold.
The finite mass and moment identities in `Mertens` control the crossing mass.
Subtracting at two thresholds then counts the reciprocal weight of the intervening
dense products. Each occurrence of a repeated prime is a separate step.
-/

@[expose] public section

namespace Sidep.ShiftedDivisors.DenseLower

open Finset Real Mertens
open scoped Classical

variable {a d m n p q : ℕ} {t Y Z B lo hi : ℝ}

/-- Positive `t`-dense integers up to `Z` with every prime factor greater than seven. -/
noncomputable def denseRoughUpTo (Z t : ℝ) : Finset ℕ :=
  (denseUpTo Z t).filter (Rough 7)

theorem mem_denseRoughUpTo :
    d ∈ denseRoughUpTo Z t ↔ (d : ℝ) ≤ Z ∧ TDense t d ∧ Rough 7 d := by
  rw [denseRoughUpTo, mem_filter, mem_denseUpTo, and_assoc]

noncomputable def nodes (t Y : ℝ) : Finset ℕ :=
  (denseRoughUpTo Y t).filter fun d => (d : ℝ) < Y

theorem mem_nodes :
    d ∈ nodes t Y ↔ (d : ℝ) < Y ∧ TDense t d ∧ Rough 7 d := by
  rw [nodes, mem_filter, mem_denseRoughUpTo]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩

/-- Half-open endpoints make subtraction of two stopping identities exact. -/
noncomputable def slice (t lo hi : ℝ) : Finset ℕ :=
  (nodes t hi).filter fun d => lo ≤ (d : ℝ)

theorem mem_slice :
    d ∈ slice t lo hi ↔ lo ≤ (d : ℝ) ∧ (d : ℝ) < hi ∧ TDense t d ∧ Rough 7 d := by
  rw [slice, mem_filter, mem_nodes, and_comm]

private theorem rough_mul (left : Rough 7 a) (right : Rough 7 d) : Rough 7 (a * d) := by
  refine ⟨Nat.mul_pos left.pos right.pos, ?_⟩
  intro p prime divides
  exact (prime.dvd_mul.mp divides).elim (left.gt prime) (right.gt prime)

private theorem rough_prime (prime : p.Prime) (large : (7 : ℝ) < p) : Rough 7 p := by
  refine ⟨prime.pos, ?_⟩
  intro q hq divides
  rwa [(Nat.prime_dvd_prime_iff_eq hq prime).mp divides]

/-! ## The canonical predecessor of a non-root node -/

/-- Last excluded integer. The largest prime factor itself can still be appended. -/
def cursor (a : ℕ) : ℕ := max 7 (a.primeFactors.sup id - 1)

@[simp] theorem cursor_one : cursor 1 = 7 := by simp [cursor]

theorem cursor_ge (a : ℕ) : 7 ≤ cursor a := le_max_left _ _

private theorem cursor_lt_iff (large : 7 < p) :
    cursor a < p ↔ ∀ q ∈ a.primeFactors, q ≤ p := by
  have test : cursor a < p ↔ a.primeFactors.sup id ≤ p := by
    unfold cursor
    omega
  exact test.trans Finset.sup_le_iff

private theorem cursor_fits (ht : 7 ≤ t) (ha : 0 < a) : (cursor a : ℝ) ≤ t * a := by
  have bound : a.primeFactors.sup id ≤ a := Finset.sup_le_iff.mpr fun _ member =>
    Nat.le_of_dvd ha (Nat.dvd_of_mem_primeFactors member)
  have le : cursor a ≤ max 7 a := by unfold cursor; omega
  refine (Nat.cast_le.mpr le).trans ?_
  rw [Nat.cast_max, Nat.cast_ofNat]
  exact max_le (ht.trans (le_mul_of_one_le_right (by linarith) (Nat.one_le_cast.mpr ha)))
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))

theorem cursor_child (ha : 0 < a) (child : p ∈ children t a (cursor a)) :
    cursor (a * p) = p - 1 := by
  obtain ⟨after, _, prime⟩ := mem_children.mp child
  have large := (cursor_ge a).trans_lt after
  have upper := (cursor_lt_iff large).mp after
  have greatest : (a * p).primeFactors.sup id = p := by
    apply le_antisymm
    · refine Finset.sup_le_iff.mpr fun q member => ?_
      obtain ⟨hq, divides, _⟩ := Nat.mem_primeFactors.mp member
      rcases hq.dvd_mul.mp divides with left | right
      · exact upper q (Nat.mem_primeFactors.mpr ⟨hq, left, ha.ne'⟩)
      · exact ((Nat.prime_dvd_prime_iff_eq hq prime).mp right).le
    · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr
        ⟨prime, Nat.dvd_mul_left p a, Nat.mul_ne_zero ha.ne' prime.ne_zero⟩)
  rw [cursor, greatest, max_eq_right (by omega)]

private theorem exists_parent (ht : 7 ≤ t) (dense : TDense t d) (rough : Rough 7 d)
    (ne : d ≠ 1) :
    ∃ a p, d = a * p ∧ TDense t a ∧ p ∈ children t a (cursor a) := by
  apply Or.resolve_left _ ne
  refine dense.induction_prime_powers
    (P := fun m => m = 1 ∨ ∃ a p, m = a * p ∧ TDense t a ∧ p ∈ children t a (cursor a))
    (Or.inl rfl) ?_
  intro u p e init _ prime divides positive order fits
  cases e with
  | zero => omega
  | succ e =>
    have large : 7 < p := by exact_mod_cast rough.gt prime divides
    have allowed := init.mul_prime_pow (by linarith) prime fits e
    refine Or.inr ⟨u * p ^ e, p, by rw [pow_succ, mul_assoc], allowed,
      mem_children.mpr ⟨(cursor_lt_iff large).mpr ?_, ?_, prime⟩⟩
    · intro q member
      obtain ⟨hq, divisor, _⟩ := Nat.mem_primeFactors.mp member
      rcases hq.dvd_mul.mp divisor with left | right
      · exact (order _ hq left).le
      · exact ((Nat.prime_dvd_prime_iff_eq hq prime).mp (hq.dvd_of_dvd_pow right)).le
    · exact fits.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.le_mul_of_pos_right u (pow_pos prime.pos e))) (by linarith))

/-! ## Finite cancellation: each non-root node occurs as a child exactly once -/

noncomputable def edges (t Y : ℝ) : Finset (Σ _ : ℕ, ℕ) :=
  (nodes t Y).sigma fun a => children t a (cursor a)

noncomputable def crossings (t Y : ℝ) : Finset (Σ _ : ℕ, ℕ) :=
  (edges t Y).filter fun edge => ¬((edge.1 * edge.2 : ℕ) : ℝ) < Y

private theorem internal_sum (ht : 7 ≤ t) (Y : ℝ) (f : ℕ → ℕ → ℝ) :
    (∑ e ∈ edges t Y with ((e.1 * e.2 : ℕ) : ℝ) < Y, f (e.1 * e.2) (e.2 - 1)) =
      ∑ d ∈ (nodes t Y).erase 1, f d (cursor d) := by
  refine sum_bij (fun e _ => e.1 * e.2) ?_ ?_ ?_ ?_
  · rintro ⟨a, p⟩ member
    obtain ⟨entry, small⟩ := mem_filter.mp member
    obtain ⟨parent, child⟩ := mem_sigma.mp entry
    obtain ⟨_, dense, rough⟩ := mem_nodes.mp parent
    obtain ⟨after, fits, prime⟩ := mem_children.mp child
    have large : 7 < p := (cursor_ge a).trans_lt after
    have big := prime.one_lt.trans_le (Nat.le_mul_of_pos_left p dense.pos)
    exact mem_erase.mpr ⟨big.ne', mem_nodes.mpr ⟨small,
      dense.mul_prime (by linarith) prime fits,
      rough_mul rough (rough_prime prime (by exact_mod_cast large))⟩⟩
  · rintro ⟨a, p⟩ first ⟨d, q⟩ second equal
    obtain ⟨left, hp⟩ := mem_sigma.mp (mem_filter.mp first).1
    obtain ⟨right, hq⟩ := mem_sigma.mp (mem_filter.mp second).1
    change a * p = d * q at equal
    have ap := cursor_child (mem_nodes.mp left).2.1.pos hp
    have dq := cursor_child (mem_nodes.mp right).2.1.pos hq
    have same : p - 1 = q - 1 := ap.symm.trans ((congrArg cursor equal).trans dq)
    have ppos : 0 < p := (mem_children.mp hp).2.2.pos
    have qpos : 0 < q := (mem_children.mp hq).2.2.pos
    have pq : p = q := by omega
    subst q
    have ad := Nat.mul_right_cancel ppos equal
    subst d
    rfl
  · intro d member
    obtain ⟨ne, record⟩ := mem_erase.mp member
    obtain ⟨small, dense, rough⟩ := mem_nodes.mp record
    obtain ⟨a, p, split, initial, child⟩ := exists_parent ht dense rough ne
    have divides : a ∣ d := ⟨p, split⟩
    have below := (Nat.cast_le.mpr (Nat.le_of_dvd dense.pos divides)).trans_lt small
    have parent := mem_nodes.mpr ⟨below, initial, rough.of_dvd divides⟩
    refine ⟨⟨a, p⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨parent, child⟩, ?_⟩, split.symm⟩
    exact split ▸ small
  · intro e member
    obtain ⟨parent, child⟩ := mem_sigma.mp (mem_filter.mp member).1
    rw [cursor_child (mem_nodes.mp parent).2.1.pos child]

private theorem cancel (ht : 7 ≤ t) (hY : 1 < Y) (f : ℕ → ℕ → ℝ)
    (split : ∀ a ∈ nodes t Y, f a (cursor a) = f a ⌊t * a⌋₊ +
      ∑ p ∈ children t a (cursor a), f (a * p) (p - 1)) :
    f 1 7 = (∑ a ∈ nodes t Y, f a ⌊t * a⌋₊) +
      ∑ e ∈ crossings t Y, f (e.1 * e.2) (e.2 - 1) := by
  have root : 1 ∈ nodes t Y :=
    mem_nodes.mpr ⟨by simpa using hY, tDense_one t, rough_one 7⟩
  have total := sum_congr rfl split
  rw [sum_add_distrib, sum_sigma' (σ := fun _ : ℕ => ℕ)] at total
  have partition := sum_filter_add_sum_filter_not (edges t Y)
    (fun e => ((e.1 * e.2 : ℕ) : ℝ) < Y) (fun e => f (e.1 * e.2) (e.2 - 1))
  rw [internal_sum ht Y f] at partition
  have removed := add_sum_erase (nodes t Y) (fun a => f a (cursor a)) root
  rw [cursor_one] at removed
  unfold crossings
  unfold edges at partition ⊢
  linarith only [total, partition, removed]

/-- Total mass at the first products at least `Y`. -/
noncomputable def crossingMass (t Y : ℝ) : ℝ :=
  ∑ e ∈ crossings t Y, mass 7 (e.1 * e.2) (e.2 - 1)

theorem crossingMass_nonneg (t Y : ℝ) : 0 ≤ crossingMass t Y :=
  sum_nonneg fun _ _ => div_nonneg (V_pos _ _).le (Nat.cast_nonneg _)

theorem stopping_mass (ht : 7 ≤ t) (hY : 1 < Y) :
    1 = (∑ a ∈ nodes t Y, mass 7 a ⌊t * a⌋₊) + crossingMass t Y := by
  rw [← mass_root 7]
  exact cancel ht hY (mass 7) fun a member =>
    mass_split (cursor_ge a) (cursor_fits ht (mem_nodes.mp member).2.1.pos)

theorem stopping_moment (ht : 7 ≤ t) (hY : 1 < Y) :
    log t = (∑ a ∈ nodes t Y, moment 7 t a ⌊t * a⌋₊) +
      ∑ e ∈ crossings t Y, moment 7 t (e.1 * e.2) (e.2 - 1) := by
  rw [← moment_root 7 t]
  refine cancel ht hY (moment 7 t) ?_
  intro a member
  have pos := (mem_nodes.mp member).2.1.pos
  exact moment_split (cursor_ge a) (by linarith) pos (cursor_fits ht pos)

private theorem sum_moment_bounds {α : Type} (s : Finset α) (a i : α → ℕ)
    (bounds : ∀ x ∈ s, lo ≤ potential 7 t (a x) (i x) ∧ potential 7 t (a x) (i x) ≤ hi) :
    (∑ x ∈ s, mass 7 (a x) (i x)) * lo ≤ ∑ x ∈ s, moment 7 t (a x) (i x) ∧
    (∑ x ∈ s, moment 7 t (a x) (i x)) ≤ (∑ x ∈ s, mass 7 (a x) (i x)) * hi := by
  rw [sum_mul, sum_mul]
  have nonneg (x : α) : 0 ≤ mass 7 (a x) (i x) :=
    div_nonneg (V_pos _ _).le (Nat.cast_nonneg _)
  exact ⟨sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (bounds x hx).1 (nonneg x),
    sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (bounds x hx).2 (nonneg x)⟩

/-- The stopping estimate with constants independent of both parameters. -/
theorem crossingMass_bounds (ht : 7 ≤ t) (hY : 1 < Y) :
    log t - 10 ≤ crossingMass t Y * log (t * Y) ∧
    crossingMass t Y * log (t * Y) ≤ 2 * (log t + 10) := by
  have terminal : ∀ a ∈ nodes t Y,
      -10 ≤ potential 7 t a ⌊t * a⌋₊ ∧ potential 7 t a ⌊t * a⌋₊ ≤ 10 := by
    intro a ha
    have pos := (mem_nodes.mp ha).2.1.pos
    exact abs_le.mp (terminal_potential_bound le_rfl
      (one_le_mul_of_one_le_of_one_le (by linarith) (Nat.one_le_cast.mpr pos)))
  have crossed : ∀ e ∈ crossings t Y,
      log (t * Y) / 2 - 10 ≤ potential 7 t (e.1 * e.2) (e.2 - 1) ∧
      potential 7 t (e.1 * e.2) (e.2 - 1) ≤ log (t * Y) + 10 := by
    intro e he
    obtain ⟨entry, hit⟩ := mem_filter.mp he
    obtain ⟨parent, child⟩ := mem_sigma.mp entry
    obtain ⟨small, dense, _⟩ := mem_nodes.mp parent
    obtain ⟨_, fits, prime⟩ := mem_children.mp child
    exact crossing_potential_bounds le_rfl (by linarith) dense.pos prime fits small (not_lt.mp hit)
  obtain ⟨a, b⟩ := sum_moment_bounds (nodes t Y) (fun d => d) (fun d => ⌊t * d⌋₊) terminal
  obtain ⟨c, d⟩ := sum_moment_bounds (crossings t Y) (fun e => e.1 * e.2) (fun e => e.2 - 1)
    crossed
  have mass_eq := stopping_mass ht hY
  have moment_eq := stopping_moment ht hY
  unfold crossingMass at mass_eq ⊢
  constructor <;> linarith only [a, b, c, d, mass_eq, moment_eq]

/-! ## A fixed positive reciprocal weight between two powers of a real base -/

theorem crossingMass_sub (ht : 7 ≤ t) (hlo : 1 < lo) (order : lo ≤ hi) :
    crossingMass t lo - crossingMass t hi =
      ∑ d ∈ slice t lo hi, mass 7 d ⌊t * d⌋₊ := by
  have previous : (nodes t hi).filter (fun d : ℕ => ¬ lo ≤ (d : ℝ)) = nodes t lo := by
    ext d
    rw [mem_filter, mem_nodes, mem_nodes, not_le]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans_le order, h.2⟩, h.1⟩⟩
  have partition := sum_filter_add_sum_filter_not (nodes t hi) (fun d => lo ≤ (d : ℝ))
    (fun d => mass 7 d ⌊t * d⌋₊)
  rw [previous] at partition
  unfold slice
  linarith only [partition, stopping_mass ht hlo, stopping_mass ht (hlo.trans_le order)]

private theorem crossing_gap (ht : 7 ≤ t) (large : 320 ≤ log t) (hB : t ≤ B) :
    5 / 4 ≤ (crossingMass t (B ^ 8) - crossingMass t (B ^ 20)) * log B := by
  have positive : 0 < t := by linarith
  have big : 1 < B := by linarith
  have left := (crossingMass_bounds ht (one_lt_pow₀ big (by decide : (8 : ℕ) ≠ 0))).1
  have right := (crossingMass_bounds ht (one_lt_pow₀ big (by decide : (20 : ℕ) ≠ 0))).2
  rw [log_mul positive.ne' (by positivity), log_pow, Nat.cast_ofNat] at left right
  have le := mul_le_mul_of_nonneg_left (log_le_log positive hB) (crossingMass_nonneg t (B ^ 8))
  have nonneg := mul_nonneg (crossingMass_nonneg t (B ^ 20))
    (log_nonneg (by linarith : 1 ≤ t))
  linarith only [left, right, le, nonneg, large]

private theorem slice_mass_le (ht : 7 ≤ t) (big : 1 < B) (lower : B ^ 8 ≤ d) :
    mass 7 d ⌊t * d⌋₊ * (8 * log B) ≤ 10 * (1 / (d : ℝ)) := by
  have one : 1 ≤ B ^ 8 := one_le_pow₀ big.le
  have le := lower.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith : 1 ≤ t))
  have pos := one.trans le
  have major := (V_floor_bounds (b := 7) le_rfl pos).2
  rw [le_div_iff₀ (log_pos (by linarith : 1 < 2 * (t * d)))] at major
  have minor := log_le_log (by linarith : 0 < B ^ 8)
    (by linarith : B ^ 8 ≤ 2 * (t * d))
  rw [log_pow, Nat.cast_ofNat] at minor
  have product := (mul_le_mul_of_nonneg_left minor (V_pos 7 ⌊t * d⌋₊).le).trans major
  rw [mass, div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right product (Nat.cast_nonneg d)).trans_eq (by ring)

theorem reciprocal_slice_of_large (ht : 7 ≤ t) (large : 320 ≤ log t) (hB : t ≤ B) :
    1 ≤ ∑ d ∈ slice t (B ^ 8) (B ^ 20), 1 / (d : ℝ) := by
  have big : 1 < B := by linarith
  have gap := crossing_gap ht large hB
  rw [crossingMass_sub ht (one_lt_pow₀ big (by decide))
    (pow_le_pow_right₀ big.le (by decide))] at gap
  have total : (∑ d ∈ slice t (B ^ 8) (B ^ 20), mass 7 d ⌊t * d⌋₊) * (8 * log B) ≤
      10 * ∑ d ∈ slice t (B ^ 8) (B ^ 20), 1 / (d : ℝ) := by
    rw [sum_mul, mul_sum]
    exact sum_le_sum fun _ member => slice_mass_le ht big (mem_slice.mp member).1
  linarith only [gap, total]

/-- The shift is fixed once and for all. We only need `log T ≥ 320`. -/
def shiftExponent : ℕ := 399

def shiftFactor : ℕ := 11 ^ shiftExponent

noncomputable def T : ℝ := 11 ^ (shiftExponent + 1)

theorem T_eq : T = 11 * (shiftFactor : ℝ) := by
  rw [T, shiftFactor, Nat.cast_pow, Nat.cast_ofNat, pow_succ']

theorem shiftFactor_pos : 0 < shiftFactor := pow_pos (by decide) _

theorem shiftFactor_le_T : (shiftFactor : ℝ) ≤ T := by
  rw [T_eq]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)

theorem T_large : 1000000 ≤ T := by
  have le : (11 : ℝ) ^ 6 ≤ T :=
    pow_le_pow_right₀ (by norm_num) (show 6 ≤ shiftExponent + 1 by decide)
  exact le_trans (by norm_num) le

theorem log_T_lower : 320 ≤ log T := by
  have lower := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 11)
  rw [T, log_pow]
  norm_num [shiftExponent] at lower ⊢
  linarith

/-- No external dense-number estimate: the lower bound is obtained by stopping twice. -/
theorem reciprocal_slice (hB : T ≤ B) :
    1 ≤ ∑ d ∈ slice T (B ^ 8) (B ^ 20), 1 / (d : ℝ) :=
  reciprocal_slice_of_large (by linarith only [T_large]) log_T_lower hB

/-! ## Transfer to density parameter eleven -/

theorem shift_dense (dense : TDense T d) : TDense 11 (shiftFactor * d) := by
  have base : TDense 11 shiftFactor := by
    have prime : Nat.Prime 11 := by decide
    simpa only [one_mul, shiftFactor] using
      (tDense_one 11).mul_prime_pow (by norm_num) prime (by norm_num) shiftExponent
  refine dense.induction_prime_powers (P := fun m => TDense 11 (shiftFactor * m))
    (by simpa) ?_
  intro u p e _ previous prime _ _ _ fits
  rw [← mul_assoc]
  refine previous.mul_prime_pow (by norm_num) prime ?_ e
  rwa [Nat.cast_mul, ← mul_assoc, ← T_eq]

theorem shift_rough (rough : Rough 7 d) : Rough 7 (shiftFactor * d) := by
  refine rough_mul ⟨shiftFactor_pos, ?_⟩ rough
  intro p hp divides
  have prime : Nat.Prime 11 := by decide
  rw [(Nat.prime_dvd_prime_iff_eq hp prime).mp (hp.dvd_of_dvd_pow divides)]
  norm_num

private theorem exists_base {e : ℕ} (ne : e ≠ 0) (big : T ^ e ≤ Y) :
    ∃ B : ℝ, T ≤ B ∧ B ^ e = Y := by
  have Tpos : 0 ≤ T := by linarith only [T_large]
  have nonneg := (pow_nonneg Tpos e).trans big
  have root := Real.rpow_inv_natCast_pow nonneg ne
  exact ⟨_, (pow_le_pow_iff_left₀ Tpos (Real.rpow_nonneg nonneg _) ne).mp
    (big.trans_eq root.symm), root⟩

private theorem shift_slice (hB : T ≤ B) (member : d ∈ slice T (B ^ 8) (B ^ 20)) :
    shiftFactor * d ∈ slice 11 (B ^ 8) ((B ^ 8) ^ 3) := by
  obtain ⟨lower, upper, dense, rough⟩ := mem_slice.mp member
  have pos : (0 : ℝ) < shiftFactor := Nat.cast_pos.mpr shiftFactor_pos
  have big : 1 ≤ B := by linarith only [T_large, hB]
  refine mem_slice.mpr ⟨?_, ?_, shift_dense dense, shift_rough rough⟩
  · exact lower.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left d shiftFactor_pos))
  · rw [Nat.cast_mul]
    calc
      _ < (shiftFactor : ℝ) * B ^ 20 := mul_lt_mul_of_pos_left upper pos
      _ ≤ B ^ 4 * B ^ 20 := mul_le_mul_of_nonneg_right
        ((shiftFactor_le_T.trans hB).trans (le_self_pow₀ big (by decide))) (by positivity)
      _ = (B ^ 8) ^ 3 := by ring

/-- The window construction can take `Y ≤ m < Y^3`. In particular `Z ≥ Y^15`
ensures `m^4 ≤ Z/m`, as required when the roughness cutoff is `m^3`. -/
theorem reciprocal_window (hY : T ^ 8 ≤ Y) :
    1 / (shiftFactor : ℝ) ≤ ∑ m ∈ slice 11 Y (Y ^ 3), 1 / (m : ℝ) := by
  obtain ⟨B, hB, rfl⟩ := exists_base (by decide : (8 : ℕ) ≠ 0) hY
  calc
    _ ≤ 1 / (shiftFactor : ℝ) * ∑ d ∈ slice T (B ^ 8) (B ^ 20), 1 / (d : ℝ) :=
      le_mul_of_one_le_right (by positivity) (reciprocal_slice hB)
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum_of_injOn (shiftFactor * ·) ?_ ?_ ?_ (fun _ _ _ => by positivity)
      · exact fun _ _ _ _ same => Nat.mul_left_cancel shiftFactor_pos same
      · intro m member
        obtain ⟨d, record, rfl⟩ := mem_image.mp member
        exact shift_slice hB record
      · intro d _
        rw [Nat.cast_mul]
        exact le_of_eq (by ring)

theorem reciprocal_window_closed (hY : T ^ 8 ≤ Y) :
    1 / (shiftFactor : ℝ) ≤
      ∑ m ∈ (denseRoughUpTo (Y ^ 3) 11).filter (fun m : ℕ => Y ≤ (m : ℝ)), 1 / (m : ℝ) := by
  refine (reciprocal_window hY).trans (sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => by positivity))
  intro m member
  obtain ⟨lower, upper, dense, rough⟩ := mem_slice.mp member
  exact mem_filter.mpr ⟨mem_denseRoughUpTo.mpr ⟨upper.le, dense, rough⟩, lower⟩

theorem window_large (hY : T ^ 8 ≤ Y) : 1000000 ≤ Y :=
  T_large.trans ((le_self_pow₀ (by linarith only [T_large] : 1 ≤ T) (by decide)).trans hY)

theorem window_fits (hZ : Y ^ 15 ≤ Z) (member : d ∈ slice 11 Y (Y ^ 3)) :
    (d : ℝ) ^ 5 ≤ Z := by
  rw [show Y ^ 15 = (Y ^ 3) ^ 5 by ring] at hZ
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (mem_slice.mp member).2.1.le 5).trans hZ

/-- The sum that results from the lower count of rough complementary factors. -/
theorem weighted_window (hY : T ^ 8 ≤ Y) :
    1 / (3 * (shiftFactor : ℝ) * log Y) ≤
      ∑ d ∈ slice 11 Y (Y ^ 3), 1 / ((d : ℝ) * log d) := by
  have big : 1 < Y := by linarith only [window_large hY]
  have positive := log_pos big
  calc
    _ = 1 / (shiftFactor : ℝ) / (3 * log Y) := by ring
    _ ≤ (∑ d ∈ slice 11 Y (Y ^ 3), 1 / (d : ℝ)) / (3 * log Y) :=
      div_le_div_of_nonneg_right (reciprocal_window hY) (by positivity)
    _ ≤ _ := by
      rw [sum_div]
      refine sum_le_sum fun d member => ?_
      obtain ⟨lower, upper, dense, _⟩ := mem_slice.mp member
      have dpos : 0 < (d : ℝ) := Nat.cast_pos.mpr dense.pos
      have logpos := log_pos (big.trans_le lower)
      have le := log_le_log dpos upper.le
      rw [log_pow, Nat.cast_ofNat] at le
      calc
        _ = 1 / ((d : ℝ) * (3 * log Y)) := by ring
        _ ≤ _ := one_div_le_one_div_of_le (mul_pos dpos logpos)
          (mul_le_mul_of_nonneg_left le dpos.le)

/-! ## Turning the reciprocal weight into a pointwise count

For `d` in the slice, first take a prime `B^7 < p ≤ B^8` and then a prime
`B < q ≤ W = B^30/(d*p)`. We have `p ≤ d` and `B² ≤ W ≤ B^15 ≤ d*p`.
Both steps therefore preserve density. The first prime interval has positive
reciprocal weight, and Chebyshev supplies enough choices for the last prime.
-/

variable {W : ℝ}

private theorem base_gt_one (hB : T ≤ B) : 1 < B := by linarith only [hB, T_large]

private noncomputable def middlePrimes (B : ℝ) : Finset ℕ :=
  (Ioc ⌊B ^ 7⌋₊ ⌊B ^ 8⌋₊).filter Nat.Prime

private theorem mem_middlePrimes :
    p ∈ middlePrimes B ↔ B ^ 7 < p ∧ (p : ℝ) ≤ B ^ 8 ∧ p.Prime := by
  rw [middlePrimes, mem_filter, mem_Ioc]
  exact ⟨fun h => ⟨(Nat.floor_lt' h.2.ne_zero).mp h.1.1,
    (Nat.le_floor_iff' h.2.ne_zero).mp h.1.2, h.2⟩, fun h =>
    ⟨⟨(Nat.floor_lt' h.2.2.ne_zero).mpr h.1, Nat.le_floor h.2.1⟩, h.2.2⟩⟩

private theorem middle_prime_term (hB : T ≤ B) (member : p ∈ middlePrimes B) :
    log p / ((p : ℝ) - 1) ≤ 16 * log B * (1 / (p : ℝ)) := by
  obtain ⟨_, upper, prime⟩ := mem_middlePrimes.mp member
  have two : 2 ≤ (p : ℝ) := by exact_mod_cast prime.two_le
  have big := base_gt_one hB
  have log_le := log_le_log (Nat.cast_pos.mpr prime.pos) upper
  rw [log_pow, Nat.cast_ofNat] at log_le
  have positive : 0 < (p : ℝ) - 1 := by linarith
  refine (div_le_div_of_nonneg_right log_le positive.le).trans ?_
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ positive (Nat.cast_pos.mpr prime.pos)]
  linarith only [mul_le_mul_of_nonneg_left two (log_nonneg big.le)]

private theorem middle_reciprocal (hB : T ≤ B) :
    1 / 32 ≤ ∑ p ∈ middlePrimes B, 1 / (p : ℝ) := by
  have big := base_gt_one hB
  have lower : 1 ≤ B ^ 7 := one_le_pow₀ big.le
  have upper : B ^ 7 ≤ B ^ 8 := pow_le_pow_right₀ big.le (by decide)
  have low_err := (abs_le.mp (A_floor_sub_log_bound (b := 1) (by decide) lower)).2
  have high_err := (abs_le.mp (A_floor_sub_log_bound (b := 1) (by decide) (lower.trans upper))).1
  rw [log_pow, Nat.cast_ofNat] at low_err high_err
  have split := A_add ((Nat.one_le_floor_iff _).mpr lower) (Nat.floor_mono upper)
  have estimate : A ⌊B ^ 7⌋₊ ⌊B ^ 8⌋₊ ≤
      16 * log B * ∑ p ∈ middlePrimes B, 1 / (p : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun _ member => middle_prime_term hB member
  have large := log_T_lower.trans (log_le_log (by linarith only [T_large]) hB)
  refine le_of_mul_le_mul_left ?_ (log_pos big)
  linarith only [low_err, high_err, split, estimate, large]

private noncomputable def finalPrimes (B W : ℝ) : Finset ℕ :=
  ⌊W⌋₊.primesLE.filter fun q => B < (q : ℝ)

private theorem mem_finalPrimes :
    q ∈ finalPrimes B W ↔ B < q ∧ (q : ℝ) ≤ W ∧ q.Prime := by
  rw [finalPrimes, mem_filter, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.2, (Nat.le_floor_iff' h.1.2.ne_zero).mp h.1.1, h.1.2⟩,
    fun h => ⟨⟨Nat.le_floor h.2.1, h.2.2⟩, h.1⟩⟩

private theorem prime_count (hW : 4 ≤ W) :
    W ≤ 4 * log W * (⌊W⌋₊.primesLE.card : ℝ) := by
  have four : 4 ≤ ⌊W⌋₊ := (Nat.le_floor (by exact_mod_cast hW : ((4 : ℕ) : ℝ) ≤ W))
  have big : (4 : ℝ) ≤ ⌊W⌋₊ := by exact_mod_cast four
  have prime_bound := Chebyshev.pi_ge_of_four_le four
  rw [← Nat.primesLE_card_eq_primeCounting,
    div_le_iff₀ (log_pos (by linarith : (1 : ℝ) < ⌊W⌋₊))] at prime_bound
  have half := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at half
  have scaled := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) ⌊W⌋₊)
  have log_le := log_le_log (by linarith : (0 : ℝ) < ⌊W⌋₊)
    (Nat.floor_le (by linarith : 0 ≤ W))
  have weighted := mul_le_mul_of_nonneg_right log_le (Nat.cast_nonneg ⌊W⌋₊.primesLE.card)
  linarith only [prime_bound, scaled, weighted, big, Nat.lt_floor_add_one W]

private theorem prime_count_split (hB : 0 ≤ B) (W : ℝ) :
    (⌊W⌋₊.primesLE.card : ℝ) ≤ (finalPrimes B W).card + B := by
  have small : (⌊W⌋₊.primesLE.filter fun p : ℕ => ¬ B < (p : ℝ)) ⊆ Ioc 0 ⌊B⌋₊ := by
    intro p member
    obtain ⟨prime, bound⟩ := mem_filter.mp member
    exact mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE prime).pos, Nat.le_floor (not_lt.mp bound)⟩
  have count := card_le_card small
  rw [Nat.card_Ioc, Nat.sub_zero] at count
  unfold finalPrimes
  conv_lhs => rw [← card_filter_add_card_filter_not (fun p : ℕ => B < (p : ℝ)), Nat.cast_add]
  exact add_le_add_right ((Nat.cast_le.mpr count).trans (Nat.floor_le hB)) _

private theorem log_base_small (hB : T ≤ B) : 240 * log B ≤ B := by
  have big := T_large.trans hB
  have compare := log_le_sub_one_of_pos (by linarith : 0 < B / 1000)
  rw [log_div (by linarith) (by norm_num)] at compare
  linarith only [big, compare, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000)]

private theorem final_count (hB : T ≤ B) (lower : B ^ 2 ≤ W) (upper : W ≤ B ^ 30) :
    W ≤ 240 * log B * (finalPrimes B W).card := by
  have big := base_gt_one hB
  have pos : 0 < B := by linarith
  have logpos := log_pos big
  have four : 4 ≤ W :=
    (show 4 ≤ B by linarith only [hB, T_large]).trans ((le_self_pow₀ big.le (by decide)).trans lower)
  have log_le := log_le_log (by linarith : 0 < W) upper
  rw [log_pow, Nat.cast_ofNat] at log_le
  have total : W ≤ 120 * log B * ((finalPrimes B W).card + B) := by
    refine (prime_count four).trans (mul_le_mul ?_ (prime_count_split pos.le W)
      (Nat.cast_nonneg _) (by positivity))
    linarith only [log_le]
  rw [sq] at lower
  linarith only [total, lower, mul_le_mul_of_nonneg_right (log_base_small hB) pos.le]

private noncomputable def starters (B : ℝ) : Finset (ℕ × ℕ) :=
  slice T (B ^ 8) (B ^ 20) ×ˢ middlePrimes B

private noncomputable def capacity (B : ℝ) (n : ℕ) : ℝ := B ^ 30 / n

private noncomputable def constructions (B : ℝ) : Finset (Σ _ : ℕ × ℕ, ℕ) :=
  (starters B).sigma fun pair => finalPrimes B (capacity B (pair.1 * pair.2))

private theorem starter_size (hB : T ≤ B) (entry : (d, p) ∈ starters B) :
    B ^ 15 ≤ ((d * p : ℕ) : ℝ) ∧ ((d * p : ℕ) : ℝ) ≤ B ^ 28 := by
  obtain ⟨hd, hp⟩ := mem_product.mp entry
  obtain ⟨left, right, _, _⟩ := mem_slice.mp hd
  obtain ⟨low, high, _⟩ := mem_middlePrimes.mp hp
  have pos : 0 < B := by linarith only [hB, T_large]
  rw [Nat.cast_mul]
  constructor
  · rw [show B ^ 15 = B ^ 8 * B ^ 7 by ring]
    exact mul_le_mul left low.le (by positivity) (Nat.cast_nonneg _)
  · rw [show B ^ 28 = B ^ 20 * B ^ 8 by ring]
    exact mul_le_mul right.le high (Nat.cast_nonneg _) (by positivity)

private theorem capacity_bounds (hB : T ≤ B) (entry : (d, p) ∈ starters B) :
    B ^ 2 ≤ capacity B (d * p) ∧ capacity B (d * p) ≤ B ^ 15 := by
  have big := base_gt_one hB
  obtain ⟨lower, upper⟩ := starter_size hB entry
  have positive := (pow_pos (by linarith : 0 < B) 15).trans_le lower
  rw [capacity, le_div_iff₀ positive, div_le_iff₀ positive]
  constructor
  · exact (mul_le_mul_of_nonneg_left upper (sq_nonneg B)).trans_eq (by ring)
  · rw [show B ^ 30 = B ^ 15 * B ^ 15 by ring]
    exact mul_le_mul_of_nonneg_left lower (by positivity)

private theorem sum_capacity (B : ℝ) :
    (∑ pair ∈ starters B, capacity B (pair.1 * pair.2)) =
      B ^ 30 * ((∑ d ∈ slice T (B ^ 8) (B ^ 20), 1 / (d : ℝ)) *
        ∑ p ∈ middlePrimes B, 1 / (p : ℝ)) := by
  rw [starters, sum_product, sum_mul, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [capacity, Nat.cast_mul]
  ring

private theorem constructions_lower (hB : T ≤ B) :
    B ^ 30 ≤ 7680 * log B * (constructions B).card := by
  have big := base_gt_one hB
  have total : (∑ pair ∈ starters B, capacity B (pair.1 * pair.2)) ≤
      240 * log B * (constructions B).card := by
    rw [constructions, card_sigma, Nat.cast_sum, mul_sum]
    refine sum_le_sum ?_
    rintro ⟨d, p⟩ member
    obtain ⟨lower, upper⟩ := capacity_bounds hB member
    exact final_count hB lower (upper.trans (pow_le_pow_right₀ big.le (by decide)))
  rw [sum_capacity] at total
  have weight := mul_le_mul (reciprocal_slice hB) (middle_reciprocal hB)
    (by norm_num) (zero_le_one.trans (reciprocal_slice hB))
  linarith only [total, mul_le_mul_of_nonneg_left weight (by positivity : 0 ≤ B ^ 30)]

/-! ## Removing multiplicity

Mark the two appended primes in the product. They may coincide and they may
already divide the starting product. The ordered pair of marks still determines
the starting product uniquely, and each mark has at most thirty choices.
-/

private noncomputable def largeFactors (B : ℝ) (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => B < (p : ℝ)

private theorem largeFactors_card (hB : T ≤ B) (hn : 0 < n) (upper : (n : ℝ) ≤ B ^ 30) :
    (largeFactors B n).card ≤ 30 := by
  have big := base_gt_one hB
  have divides : (∏ p ∈ largeFactors B n, p) ∣ n :=
    (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  apply (pow_le_pow_iff_right₀ big).mp
  calc
    _ = ∏ _p ∈ largeFactors B n, B := by rw [prod_const]
    _ ≤ ∏ p ∈ largeFactors B n, (p : ℝ) :=
      prod_le_prod₀ (fun _ _ => by linarith) (fun _ hp => (mem_filter.mp hp).2.le)
    _ = ((∏ p ∈ largeFactors B n, p : ℕ) : ℝ) := (Nat.cast_prod id _).symm
    _ ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hn divides)
    _ ≤ _ := upper

private noncomputable def marked (B : ℝ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (denseRoughUpTo (B ^ 30) T).sigma fun n => largeFactors B n ×ˢ largeFactors B n

private def mark (triple : Σ _ : ℕ × ℕ, ℕ) : Σ _ : ℕ, ℕ × ℕ :=
  ⟨triple.1.1 * triple.1.2 * triple.2, triple.1.2, triple.2⟩

private theorem mark_mem (hB : T ≤ B) {triple : Σ _ : ℕ × ℕ, ℕ}
    (member : triple ∈ constructions B) : mark triple ∈ marked B := by
  rcases triple with ⟨⟨d, p⟩, q⟩
  obtain ⟨entry, last⟩ := mem_sigma.mp member
  change (d, p) ∈ starters B at entry
  change q ∈ finalPrimes B (capacity B (d * p)) at last
  obtain ⟨hd, hp⟩ := mem_product.mp entry
  obtain ⟨lower, _, dense, rough⟩ := mem_slice.mp hd
  obtain ⟨pbig, psmall, prime⟩ := mem_middlePrimes.mp hp
  obtain ⟨qbig, qsmall, last_prime⟩ := mem_finalPrimes.mp last
  have ht : 2 ≤ T := by linarith only [T_large]
  have seven : 7 < B := by linarith only [T_large, hB]
  have p_large := (le_self_pow₀ (base_gt_one hB).le (by decide)).trans_lt pbig
  have first := dense.mul_prime ht prime (psmall.trans (lower.trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))))
  have capacity_le := (capacity_bounds hB entry).2.trans (starter_size hB entry).1
  have full := first.mul_prime ht last_prime (qsmall.trans (capacity_le.trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))))
  have small : ((d * p * q : ℕ) : ℝ) ≤ B ^ 30 := by
    rw [Nat.cast_mul, mul_comm]
    exact (le_div_iff₀ (Nat.cast_pos.mpr first.pos)).mp qsmall
  have valid := mem_denseRoughUpTo.mpr ⟨small, full, rough_mul
    (rough_mul rough (rough_prime prime (seven.trans p_large)))
    (rough_prime last_prime (seven.trans qbig))⟩
  have pdiv : p ∣ d * p * q := dvd_mul_of_dvd_left (Nat.dvd_mul_left p d) q
  have first_mark : p ∈ largeFactors B (d * p * q) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime, pdiv, full.pos.ne'⟩, p_large⟩
  have second_mark : q ∈ largeFactors B (d * p * q) := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨last_prime, Nat.dvd_mul_left _ _, full.pos.ne'⟩, qbig⟩
  exact mem_sigma.mpr ⟨valid, mem_product.mpr ⟨first_mark, second_mark⟩⟩

private theorem mark_injective (B : ℝ) : Set.InjOn mark ↑(constructions B) := by
  rintro ⟨⟨d, p⟩, q⟩ member ⟨⟨a, r⟩, s⟩ _ same
  obtain ⟨entry, last⟩ := mem_sigma.mp member
  have ppos : 0 < p := (mem_middlePrimes.mp (mem_product.mp entry).2).2.2.pos
  have qpos : 0 < q := (mem_finalPrimes.mp last).2.2.pos
  have pr : p = r := congrArg (fun x : Σ _ : ℕ, ℕ × ℕ => x.2.1) same
  have qs : q = s := congrArg (fun x : Σ _ : ℕ, ℕ × ℕ => x.2.2) same
  subst r
  subst s
  have eq : d * p * q = a * p * q := congrArg Sigma.fst same
  have da := Nat.mul_right_cancel ppos (Nat.mul_right_cancel qpos eq)
  subst a
  rfl

private theorem constructions_upper (hB : T ≤ B) :
    (constructions B).card ≤ 900 * (denseRoughUpTo (B ^ 30) T).card := by
  refine (card_le_card_of_injOn mark (fun _ h => mark_mem hB h) (mark_injective B)).trans ?_
  rw [marked, card_sigma]
  calc
    _ ≤ ∑ _n ∈ denseRoughUpTo (B ^ 30) T, 900 := by
      refine sum_le_sum fun n member => ?_
      obtain ⟨upper, dense, _⟩ := mem_denseRoughUpTo.mp member
      have few := largeFactors_card hB dense.pos upper
      rw [card_product]
      exact Nat.mul_le_mul few few
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

theorem dense_count_at_power (hB : T ≤ B) :
    B ^ 30 ≤ 6912000 * log B * (denseRoughUpTo (B ^ 30) T).card := by
  have upper : ((constructions B).card : ℝ) ≤ 900 * (denseRoughUpTo (B ^ 30) T).card :=
    by exact_mod_cast constructions_upper hB
  have pos := log_pos (base_gt_one hB)
  exact (constructions_lower hB).trans
    ((mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ 7680 * log B)).trans_eq (by ring))

theorem shift_card_le (Z : ℝ) :
    (denseRoughUpTo Z T).card ≤ (denseRoughUpTo (shiftFactor * Z) 11).card := by
  refine card_le_card_of_injOn (shiftFactor * ·) ?_
    (fun _ _ _ _ same => Nat.mul_left_cancel shiftFactor_pos same)
  intro d entry
  obtain ⟨upper, dense, rough⟩ := mem_denseRoughUpTo.mp entry
  refine mem_denseRoughUpTo.mpr ⟨?_, shift_dense dense, shift_rough rough⟩
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _)

noncomputable def threshold : ℝ := shiftFactor * T ^ 30

theorem threshold_pos : 0 < threshold :=
  mul_pos (Nat.cast_pos.mpr shiftFactor_pos) (pow_pos (by linarith only [T_large]) _)

/-- Pointwise lower estimate with the construction's constant above its threshold.
The base of the construction is real, so there is no power-of-two rounding loss. -/
theorem denseRoughUpTo_large_mul (large : threshold ≤ Z) :
    Z ≤ (6912000 * (shiftFactor : ℝ)) * log Z * (denseRoughUpTo Z 11).card := by
  have pos : 0 < (shiftFactor : ℝ) := Nat.cast_pos.mpr shiftFactor_pos
  have size : T ^ 30 ≤ Z / (shiftFactor : ℝ) :=
    (le_div_iff₀ pos).mpr ((mul_comm _ _).le.trans large)
  obtain ⟨B, hB, power⟩ := exists_base (by decide : (30 : ℕ) ≠ 0) size
  have eq : (shiftFactor : ℝ) * B ^ 30 = Z := by rw [power, mul_div_cancel₀ _ pos.ne']
  have big := base_gt_one hB
  have one : 1 ≤ (shiftFactor : ℝ) := Nat.one_le_cast.mpr shiftFactor_pos
  have le : B ≤ Z := (le_self_pow₀ big.le (by decide : (30 : ℕ) ≠ 0)).trans
    ((le_mul_of_one_le_left (by positivity) one).trans_eq eq)
  have log_le := log_le_log (by linarith : 0 < B) le
  have cards := shift_card_le (B ^ 30)
  rw [eq] at cards
  have count : B ^ 30 ≤ 6912000 * log Z * (denseRoughUpTo Z 11).card := by
    have logpos := log_pos (big.trans_le le)
    exact (dense_count_at_power hB).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left log_le (by norm_num)) (Nat.cast_le.mpr cards)
      (Nat.cast_nonneg _) (by positivity))
  exact eq.symm.le.trans ((mul_le_mul_of_nonneg_left count pos.le).trans_eq (by ring))

/-- An absolute constant valid even below the starting threshold, where `1` suffices. -/
noncomputable def lowerConstant : ℝ :=
  1 / (6912000 * (shiftFactor : ℝ) + 2 * threshold)

theorem lowerConstant_pos : 0 < lowerConstant := by
  have := threshold_pos
  unfold lowerConstant
  positivity

theorem denseRoughUpTo_card_lower (hZ : 2 ≤ Z) :
    lowerConstant * (Z / log Z) ≤ (denseRoughUpTo Z 11).card := by
  have logpos := log_pos (by linarith : 1 < Z)
  have pos := threshold_pos
  have denominator : 0 < 6912000 * (shiftFactor : ℝ) + 2 * threshold := by positivity
  have bound : Z ≤ (6912000 * (shiftFactor : ℝ) + 2 * threshold) *
      log Z * (denseRoughUpTo Z 11).card := by
    rcases le_total threshold Z with large | small
    · exact (denseRoughUpTo_large_mul large).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) logpos.le)
        (Nat.cast_nonneg _))
    · have root : 1 ∈ denseRoughUpTo Z 11 :=
        mem_denseRoughUpTo.mpr ⟨by norm_num; linarith, tDense_one 11, rough_one 7⟩
      have one : (1 : ℝ) ≤ (denseRoughUpTo Z 11).card :=
        Nat.one_le_cast.mpr (card_pos.mpr ⟨1, root⟩)
      have half := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at half
      have log_lower := half.trans (log_le_log (by norm_num) hZ)
      calc
        Z ≤ threshold := small
        _ = 2 * threshold * (1 / 2) * 1 := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul (le_add_of_nonneg_left (by positivity))
          log_lower (by norm_num) denominator.le) one zero_le_one (by positivity)
  rw [lowerConstant, ← mul_div_assoc, div_le_iff₀ logpos, div_mul_eq_mul_div, one_mul,
    div_le_iff₀ denominator]
  linarith only [bound]

#print axioms stopping_mass
#print axioms stopping_moment
#print axioms crossingMass_bounds
#print axioms reciprocal_slice
#print axioms shift_dense
#print axioms shift_rough
#print axioms reciprocal_window
#print axioms reciprocal_window_closed
#print axioms window_fits
#print axioms weighted_window
#print axioms dense_count_at_power
#print axioms denseRoughUpTo_large_mul
#print axioms lowerConstant_pos
#print axioms denseRoughUpTo_card_lower

end Sidep.ShiftedDivisors.DenseLower
