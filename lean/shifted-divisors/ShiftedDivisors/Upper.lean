module

public import ShiftedDivisors.Dense
public import ShiftedDivisors.Split
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform upper bounds and the density of a fixed nonnegative shift

The real endpoints of the window enter the logarithm unchanged. Only the
integer tests use floors. At width `X / Y`, this gives a relative error
bounded by `separationConstant / log (2 * Y)` for a periodic approximation,
apart from its final incomplete period.
-/

@[expose] public section

namespace Sidep.ShiftedDivisors

open Filter Finset Real
open scoped Topology

variable {X H : ℝ}

/-! ## Exact passage between the two descriptions of separation -/

theorem noSeparatingSplit_iff_floor (nonneg : 0 ≤ H) (n : ℕ) :
    NoSeparatingSplit H n ↔ Split.nonseparating ⌊H⌋₊ n := by
  have test (u v : ℕ) (split : n = u * v) (order : Split.ordered u v) :
      (v : ℝ) ≤ H + outsideSum n v ↔
        v ≤ ⌊H⌋₊ + (∑ d ∈ u.divisors, d) * ((∑ d ∈ v.divisors, d) - v) := by
    rw [← outsideSum_coprime order.coprime, ← split, ← Nat.floor_add_natCast nonneg,
      Nat.le_floor_iff (by positivity)]
  exact ⟨fun blocked u v split order => (test u v split order).mp (blocked u v split order),
    fun blocked u v split order => (test u v split order).mpr (blocked u v split order)⟩

theorem noSeparatingSplitUpTo_eq (X : ℝ) (nonneg : 0 ≤ H) :
    noSeparatingSplitUpTo X H = Split.upTo ⌊X⌋₊ (Split.nonseparating ⌊H⌋₊) := by
  classical
  ext n
  rw [noSeparatingSplitUpTo, mem_filter, mem_Ioc, Split.mem_upTo, and_assoc,
    noSeparatingSplit_iff_floor nonneg]

theorem below_floor_iff (nonneg : 0 ≤ H) (n : ℕ) :
    Split.below ⌊H⌋₊ n ↔ ∃ h : ℕ, 0 < h ∧ (h : ℝ) ≤ H ∧ h ≤ n ∧ representable n (n - h) := by
  simp only [Split.below, le_min_iff, Nat.le_floor_iff nonneg, and_assoc]

theorem modular_floor_iff (nonneg : 0 ≤ H) (n : ℕ) :
    Split.modular ⌊H⌋₊ n ↔ ∃ h : ℕ, 0 < h ∧ (h : ℝ) ≤ H ∧
      ∃ chosen : Finset ℕ, chosen ⊆ n.divisors ∧ n ∣ h + ∑ d ∈ chosen, d := by
  simp only [Split.modular, Nat.le_floor_iff nonneg]

theorem productFailure_floor_iff (nonneg : 0 ≤ H) (n : ℕ) :
    Split.productFailure ⌊H⌋₊ n ↔ ∃ h : ℕ, (h : ℝ) ≤ H ∧
      (choices n.properDivisors (n + h)).card ≠
        (choices n.properDivisors n).card * (choices n.divisors h).card := by
  simp only [Split.productFailure, Nat.le_floor_iff nonneg]

/-! ## Theorems 2 and 6: a single constant for all real `1 ≤ H ≤ X` -/

theorem nonseparating_count_le (hH : 1 ≤ H) (hX : H ≤ X) :
    (Split.count ⌊X⌋₊ (Split.nonseparating ⌊H⌋₊) : ℝ) ≤
      separationConstant * X / log (2 * X / H) := by
  rw [Split.count, ← noSeparatingSplitUpTo_eq X (zero_le_one.trans hH)]
  exact noSeparatingSplitUpTo_card_le hH hX

/-- The upper bounds for `N_odd(X,H)`, `N(X,H)`, and `B(X,H)`, respectively. -/
theorem window_upper (hH : 1 ≤ H) (hX : H ≤ X) :
    (Split.count ⌊X⌋₊ (Split.oddBelow ⌊H⌋₊) : ℝ) ≤ separationConstant * X / log (2 * X / H) ∧
    (Split.count ⌊X⌋₊ (Split.below ⌊H⌋₊) : ℝ) ≤ separationConstant * X / log (2 * X / H) ∧
    (Split.count ⌊X⌋₊ (Split.modular ⌊H⌋₊) : ℝ) ≤ separationConstant * X / log (2 * X / H) := by
  obtain ⟨odd, below, modular⟩ := Split.window_counts ⌊X⌋₊ ⌊H⌋₊
  have last := (Nat.cast_le.mpr modular).trans (nonseparating_count_le hH hX)
  have middle := (Nat.cast_le.mpr below).trans last
  exact ⟨(Nat.cast_le.mpr odd).trans middle, middle, last⟩

/-- Count numbers at which the product fails for *some* `0 ≤ h ≤ H`. -/
theorem productFailure_upper (hH : 1 ≤ H) (hX : H ≤ X) :
    (Split.count ⌊X⌋₊ (Split.productFailure ⌊H⌋₊) : ℝ) ≤
      separationConstant * X / log (2 * X / H) :=
  (Nat.cast_le.mpr (Split.exception_counts ⌊X⌋₊ ⌊H⌋₊).2).trans (nonseparating_count_le hH hX)

/-- Even the joint failure set for both sides of `n` obeys the same bound. -/
theorem simultaneous_upper (hH : 1 ≤ H) (hX : H ≤ X) :
    (Split.count ⌊X⌋₊ (fun n => ¬ ShiftConclusions n ⌊H⌋₊) : ℝ) ≤
      separationConstant * X / log (2 * X / H) :=
  (Nat.cast_le.mpr (Split.simultaneous_count ⌊X⌋₊ ⌊H⌋₊)).trans (nonseparating_count_le hH hX)

/-- The same exceptional integers work for every integer shift in the real window. -/
theorem simultaneous_exception_set (hH : 1 ≤ H) (hX : H ≤ X) :
    ∃ exceptions : Finset ℕ, exceptions ⊆ Ioc 0 ⌊X⌋₊ ∧
      (exceptions.card : ℝ) ≤ separationConstant * X / log (2 * X / H) ∧
      ∀ n : ℕ, 0 < n → (n : ℝ) ≤ X → n ∉ exceptions → ∀ h : ℕ, (h : ℝ) ≤ H →
        (choices n.properDivisors (n + h)).card =
          (choices n.properDivisors n).card * (choices n.divisors h).card := by
  refine ⟨Split.upTo ⌊X⌋₊ (fun n => ¬ ShiftConclusions n ⌊H⌋₊), ?_,
    simultaneous_upper hH hX, ?_⟩
  · intro n member
    obtain ⟨pos, le, _⟩ := Split.mem_upTo.mp member
    exact mem_Ioc.mpr ⟨pos, le⟩
  · intro n pos bound outside h fits
    have window : ShiftConclusions n ⌊H⌋₊ := by
      by_contra failure
      exact outside (Split.mem_upTo.mpr ⟨pos, Nat.le_floor bound, failure⟩)
    exact window.product h (Nat.le_floor fits)

/-! ## Periodic approximation of the fixed-shift frequency -/

/-- The proportion of successes in one full period of the cutoff model. -/
noncomputable def cutoffDensity (Y h : ℕ) : ℝ :=
  let period := (max Y h).factorial
  (Split.count period (Split.cutoffModel Y h) : ℝ) / period

/-- For fixed `Y,h` and large enough `X` the required width is exactly
`⌊X/Y⌋`. Applying the real bound at `X/Y` leaves no rounding loss in the log. -/
theorem cutoff_error_count_le {Y h : ℕ} (positive : 0 < Y)
    (fits : (Y : ℝ) ≤ X) (wide : (h : ℝ) ≤ X / Y) :
    (Split.count ⌊X⌋₊ (Split.nonseparating (max h (⌊X⌋₊ / Y))) : ℝ) ≤
      separationConstant * X / log (2 * (Y : ℝ)) := by
  have yPos : (0 : ℝ) < Y := Nat.cast_pos.mpr positive
  have xPos := yPos.trans_le fits
  have lower : 1 ≤ X / Y := (one_le_div yPos).mpr fits
  have upper : X / Y ≤ X := div_le_self xPos.le (Nat.one_le_cast.mpr positive)
  have bound := nonseparating_count_le lower upper
  rw [show 2 * X / (X / Y) = 2 * (Y : ℝ) by field_simp] at bound
  rwa [← Nat.floor_div_natCast, max_eq_right (Nat.le_floor wide)]

/-- An incomplete period changes the numerator by at most `period`,
even when `X` is not an integer. -/
private theorem block_frequency_error {period hits actual errors : ℕ}
    (xPos : 0 < X) (pPos : 0 < period) (capacity : hits ≤ period)
    (lower : ⌊X⌋₊ / period * hits ≤ actual + errors)
    (upper : actual ≤ ⌊X⌋₊ / period * hits + ⌊X⌋₊ % period + errors) :
    |(actual : ℝ) / X - (hits : ℝ) / period| ≤ (period : ℝ) / X + (errors : ℝ) / X := by
  let blocks := ⌊X⌋₊ / period * hits
  have bottom : (blocks : ℝ) ≤ (actual : ℝ) + errors := by exact_mod_cast lower
  have top : (actual : ℝ) ≤ (blocks : ℝ) + ↑(⌊X⌋₊ % period) + errors := by exact_mod_cast upper
  have tail : (↑(⌊X⌋₊ % period) : ℝ) ≤ period := Nat.cast_le.mpr (Nat.mod_lt _ pPos).le
  have full : (blocks : ℝ) ≤ X * ((hits : ℝ) / period) ∧
      X * ((hits : ℝ) / period) ≤ (blocks : ℝ) + period := by
    unfold blocks
    rw [Nat.cast_mul, ← Nat.floor_div_natCast, show X * ((hits : ℝ) / period) =
      X / (period : ℝ) * hits by ring]
    have nonneg : (0 : ℝ) ≤ hits := Nat.cast_nonneg _
    have le : (hits : ℝ) ≤ period := Nat.cast_le.mpr capacity
    refine ⟨mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) nonneg, ?_⟩
    have room := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (X / (period : ℝ))).le nonneg
    linarith only [room, le]
  have diff : |(actual : ℝ) - X * ((hits : ℝ) / period)| ≤ (period : ℝ) + errors := by
    rw [abs_le]
    constructor <;> linarith only [bottom, top, tail, full.1, full.2]
  rw [show (actual : ℝ) / X - (hits : ℝ) / period =
      ((actual : ℝ) - X * ((hits : ℝ) / period)) / X by
        rw [sub_div, mul_div_cancel_left₀ _ xPos.ne'],
    abs_div, abs_of_pos xPos, ← add_div]
  exact div_le_div_of_nonneg_right diff xPos.le

theorem cutoffDensity_error {Y h : ℕ} (positive : 0 < Y)
    (fits : (Y : ℝ) ≤ X) (wide : (h : ℝ) ≤ X / Y) :
    |(Split.count ⌊X⌋₊ (Split.above h) : ℝ) / X - cutoffDensity Y h| ≤
      ((max Y h).factorial : ℝ) / X + separationConstant / log (2 * (Y : ℝ)) := by
  have xPos := (Nat.cast_pos.mpr positive).trans_le fits
  have error := cutoff_error_count_le positive fits wide
  have relative := div_le_div_of_nonneg_right error xPos.le
  rw [div_right_comm, mul_div_cancel_right₀ _ xPos.ne'] at relative
  obtain ⟨lower, upper⟩ := Split.cutoffModel_bounds ⌊X⌋₊ h positive
  exact (block_frequency_error xPos (Nat.factorial_pos (max Y h))
    (Split.count_le_limit _ _) lower upper).trans (add_le_add le_rfl relative)

private theorem eventually_cutoffDensity_error (h : ℕ) {Y : ℕ} (positive : 0 < Y) :
    ∀ᶠ X : ℝ in atTop,
      |(Split.count ⌊X⌋₊ (Split.above h) : ℝ) / X - cutoffDensity Y h| ≤
        ((max Y h).factorial : ℝ) / X + separationConstant / log (2 * (Y : ℝ)) := by
  filter_upwards [eventually_ge_atTop (Y : ℝ), eventually_ge_atTop ((h : ℝ) * Y)]
    with X fits large
  exact cutoffDensity_error positive fits ((le_div_iff₀ (Nat.cast_pos.mpr positive)).mpr large)

private theorem cutoff_error_tendsto :
    Tendsto (fun Y : ℕ => separationConstant / log (2 * (Y : ℝ))) atTop (𝓝 0) := by
  have growth : Tendsto (fun Y : ℕ => 2 * (Y : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp growth)

/-! ## Sublinear windows -/

/-- For `H = o(X)`, eventually `H ≤ X/Y` for any fixed `Y`. This comparison
also handles windows that shrink below one. -/
theorem nonseparating_sublinear {width : ℝ → ℝ}
    (small : Tendsto (fun X => width X / X) atTop (𝓝 0)) :
    Tendsto (fun X : ℝ =>
      (Split.count ⌊X⌋₊ (Split.nonseparating ⌊width X⌋₊) : ℝ) / X) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε positive
  obtain ⟨Y, yPos, tiny⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (cutoff_error_tendsto.eventually (gt_mem_nhds positive))).exists
  have yReal : (0 : ℝ) < Y := Nat.cast_pos.mpr yPos
  filter_upwards [eventually_ge_atTop (Y : ℝ),
    small.eventually (gt_mem_nhds (one_div_pos.mpr yReal))] with X fits narrow
  have xPos := yReal.trans_le fits
  have le : width X ≤ X / Y := by
    have bound := (div_lt_iff₀ xPos).mp narrow
    simpa only [one_div, inv_mul_eq_div] using bound.le
  have compare : ⌊width X⌋₊ ≤ max 0 (⌊X⌋₊ / Y) := by
    rw [← Nat.floor_div_natCast]
    exact (Nat.floor_mono le).trans (le_max_right _ _)
  have mono : Split.count ⌊X⌋₊ (Split.nonseparating ⌊width X⌋₊) ≤
      Split.count ⌊X⌋₊ (Split.nonseparating (max 0 (⌊X⌋₊ / Y))) :=
    Split.count_le fun _ _ _ blocked u v split order =>
      (blocked u v split order).trans (Nat.add_le_add_right compare _)
  have estimate := (Nat.cast_le.mpr mono).trans (cutoff_error_count_le (h := 0) yPos fits
    (by simpa only [Nat.cast_zero] using div_nonneg xPos.le yReal.le))
  have relative := div_le_div_of_nonneg_right estimate xPos.le
  rw [div_right_comm, mul_div_cancel_right₀ _ xPos.ne'] at relative
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact relative.trans_lt tiny

/-- Almost every integer misses all the targets below `n` in a sublinear window. -/
theorem below_sublinear {width : ℝ → ℝ}
    (small : Tendsto (fun X => width X / X) atTop (𝓝 0)) :
    Tendsto (fun X : ℝ => (Split.count ⌊X⌋₊ (Split.below ⌊width X⌋₊) : ℝ) / X) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' (nonseparating_sublinear small) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X positive using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X positive
    obtain ⟨_, first, second⟩ := Split.window_counts ⌊X⌋₊ ⌊width X⌋₊
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (first.trans second)) positive.le

theorem simultaneous_sublinear {width : ℝ → ℝ}
    (small : Tendsto (fun X => width X / X) atTop (𝓝 0)) :
    Tendsto (fun X : ℝ =>
      (Split.count ⌊X⌋₊ (fun n => ¬ ShiftConclusions n ⌊width X⌋₊) : ℝ) / X) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' (nonseparating_sublinear small) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X positive using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X positive
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Split.simultaneous_count _ _)) positive.le

/-! ## The fixed-shift density corollary -/

/-- First take `Y` large to control separation errors, then take `X` large
relative to the fixed period. Two such frequencies are close to the same
periodic proportion. Completeness applies with the full real index `X`. -/
theorem fixed_shift_limit (h : ℕ) :
    ∃ density : ℝ, Tendsto (fun X : ℝ => (Split.count ⌊X⌋₊ (Split.above h) : ℝ) / X)
      atTop (𝓝 density) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε positive
  have quarter : 0 < ε / 4 := by positivity
  obtain ⟨Y, yPos, small⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (cutoff_error_tendsto.eventually (gt_mem_nhds quarter))).exists
  have tail : Tendsto (fun X : ℝ => ((max Y h).factorial : ℝ) / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have near : ∀ᶠ X : ℝ in atTop,
      dist ((Split.count ⌊X⌋₊ (Split.above h) : ℝ) / X) (cutoffDensity Y h) < ε / 2 := by
    filter_upwards [eventually_cutoffDensity_error h yPos,
      tail.eventually (gt_mem_nhds quarter)] with X approx rest
    rw [Real.dist_eq]
    exact approx.trans_lt (by linarith only [small, rest])
  obtain ⟨start, after⟩ := eventually_atTop.1 near
  refine ⟨start, ?_⟩
  intro U largeU V largeV
  refine (dist_triangle_right _ _ (cutoffDensity Y h)).trans_lt ?_
  linarith only [after U largeU, after V largeV]

/-- Natural density of the positive integers admitting a proper sum `n + h`. -/
noncomputable def shiftDensity (h : ℕ) : ℝ := (fixed_shift_limit h).choose

theorem tendsto_shiftDensity (h : ℕ) :
    Tendsto (fun X : ℝ => (Split.count ⌊X⌋₊ (Split.above h) : ℝ) / X)
      atTop (𝓝 (shiftDensity h)) :=
  (fixed_shift_limit h).choose_spec

private theorem frequency_of_window_implication (h : ℕ) {left right : ℕ → Prop}
    (step : ∀ n, ShiftConclusions n h → left n → right n) (positive : 0 < X) :
    (Split.count ⌊X⌋₊ left : ℝ) / X ≤ (Split.count ⌊X⌋₊ right : ℝ) / X +
      (Split.count ⌊X⌋₊ (fun n => ¬ ShiftConclusions n h) : ℝ) / X := by
  have sub : Split.upTo ⌊X⌋₊ left ⊆
      Split.upTo ⌊X⌋₊ right ∪ Split.upTo ⌊X⌋₊ (fun n => ¬ ShiftConclusions n h) := by
    intro n member
    obtain ⟨pos, le, hit⟩ := Split.mem_upTo.mp member
    by_cases good : ShiftConclusions n h
    · exact mem_union.mpr (Or.inl (Split.mem_upTo.mpr ⟨pos, le, step n good hit⟩))
    · exact mem_union.mpr (Or.inr (Split.mem_upTo.mpr ⟨pos, le, good⟩))
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card sub).trans (card_union_le _ _))) positive.le

/-- The same limit counts the intersection of the semiperfect integers
with those on which the extra sum `h` is possible. -/
theorem tendsto_semiperfect_intersection (h : ℕ) :
    Tendsto (fun X : ℝ =>
      (Split.count ⌊X⌋₊ (fun n => properSum n n ∧ representable n h) : ℝ) / X)
      atTop (𝓝 (shiftDensity h)) := by
  have errors := simultaneous_sublinear (width := fun _ => (h : ℝ))
    (tendsto_const_nhds.div_atTop tendsto_id)
  simp only [Nat.floor_natCast] at errors
  have lower := (tendsto_shiftDensity h).sub errors
  have upper := (tendsto_shiftDensity h).add errors
  rw [sub_zero] at lower
  rw [add_zero] at upper
  apply lower.squeeze' upper
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X positive
    rw [sub_le_iff_le_add]
    exact frequency_of_window_implication h (fun _ good => (good.above h le_rfl).mp) positive
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X positive
    exact frequency_of_window_implication h (fun _ good => (good.above h le_rfl).mpr) positive

theorem shiftDensity_cutoff (h : ℕ) {Y : ℕ} (positive : 0 < Y) :
    |shiftDensity h - cutoffDensity Y h| ≤ separationConstant / log (2 * (Y : ℝ)) := by
  have tail : Tendsto (fun X : ℝ => ((max Y h).factorial : ℝ) / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have bound := le_of_tendsto_of_tendsto ((tendsto_shiftDensity h).sub tendsto_const_nhds).abs
    (tail.add tendsto_const_nhds) (eventually_cutoffDensity_error h positive)
  simpa using bound

theorem tendsto_cutoffDensity (h : ℕ) :
    Tendsto (fun Y : ℕ => cutoffDensity Y h) atTop (𝓝 (shiftDensity h)) := by
  rw [Metric.tendsto_nhds]
  intro ε positive
  filter_upwards [eventually_gt_atTop (0 : ℕ), cutoff_error_tendsto.eventually
    (gt_mem_nhds positive)] with Y yPos small
  rw [dist_comm, Real.dist_eq]
  exact (shiftDensity_cutoff h yPos).trans_lt small

theorem shiftDensity_le_one (h : ℕ) : shiftDensity h ≤ 1 := by
  apply le_of_tendsto (tendsto_shiftDensity h)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X positive
  exact (div_le_one positive).mpr
    ((Nat.cast_le.mpr (Split.count_le_limit _ _)).trans (Nat.floor_le positive.le))

/-- Every sufficiently large multiple of `m` works by scaling `6 = 1 + 2 + 3`
and adjoining `h` if nonzero. The finitely many skipped terms cost zero density. -/
theorem shiftDensity_of_common_multiple {h m : ℕ} (positive : 0 < m)
    (six : 6 ∣ m) (offset : h = 0 ∨ h ∣ m) :
    1 / (m : ℝ) ≤ shiftDensity h := by
  let skipped := 6 * h / m
  have correction : Tendsto (fun X : ℝ => ((skipped : ℝ) + 1) / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have limit := (tendsto_shiftDensity h).add correction
  rw [add_zero] at limit
  apply ge_of_tendsto limit
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X xPos
  have finite := Split.common_multiple_count ⌊X⌋₊ positive six offset
  have lower : ⌊X⌋₊ / m ≤ Split.count ⌊X⌋₊ (Split.above h) + skipped :=
    Nat.sub_le_iff_le_add.mp finite
  rw [← Nat.floor_div_natCast] at lower
  have realLower : (⌊X / (m : ℝ)⌋₊ : ℝ) ≤ (Split.count ⌊X⌋₊ (Split.above h) : ℝ) + skipped :=
    by exact_mod_cast lower
  rw [← add_div, le_div_iff₀ xPos, show (1 : ℝ) / m * X = X / m by ring]
  linarith only [realLower, Nat.lt_floor_add_one (X / (m : ℝ))]

theorem shiftDensity_zero_lower : 1 / 6 ≤ shiftDensity 0 := by
  simpa using shiftDensity_of_common_multiple (m := 6) (h := 0) (by decide) dvd_rfl (Or.inl rfl)

theorem shiftDensity_lower {h : ℕ} (positive : 0 < h) :
    1 / (Nat.lcm 6 h : ℝ) ≤ shiftDensity h :=
  shiftDensity_of_common_multiple (Nat.lcm_pos (by decide) positive) (Nat.dvd_lcm_left _ _)
    (Or.inr (Nat.dvd_lcm_right _ _))

theorem shiftDensity_pos (h : ℕ) : 0 < shiftDensity h := by
  rcases h.eq_zero_or_pos with rfl | positive
  · exact lt_of_lt_of_le (by norm_num) shiftDensity_zero_lower
  · have pos : (0 : ℝ) < Nat.lcm 6 h := Nat.cast_pos.mpr (Nat.lcm_pos (by decide) positive)
    exact (one_div_pos.mpr pos).trans_le (shiftDensity_lower positive)

/-- Corollary to Theorem 6, stated directly with `R_n(n+h) > 0` and real
cutoffs `X`. The set runs over all positive integers, not just odd ones. -/
theorem fixed_shift_density (h : ℕ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ (h = 0 → 1 / 6 ≤ d) ∧
      (0 < h → 1 / (Nat.lcm 6 h : ℝ) ≤ d) ∧
      Tendsto (fun X : ℝ => (Split.count ⌊X⌋₊
        (fun n => 0 < (choices n.properDivisors (n + h)).card) : ℝ) / X) atTop (𝓝 d) := by
  refine ⟨shiftDensity h, shiftDensity_pos h, shiftDensity_le_one h, ?_, shiftDensity_lower, ?_⟩
  · rintro rfl
    exact shiftDensity_zero_lower
  · have same : (fun n : ℕ => 0 < (choices n.properDivisors (n + h)).card) = Split.above h :=
      funext fun _ => propext Split.above_iff_count_pos.symm
    rw [same]
    exact tendsto_shiftDensity h

#print axioms noSeparatingSplitUpTo_eq
#print axioms below_floor_iff
#print axioms modular_floor_iff
#print axioms productFailure_floor_iff
#print axioms nonseparating_count_le
#print axioms window_upper
#print axioms productFailure_upper
#print axioms simultaneous_upper
#print axioms simultaneous_exception_set
#print axioms cutoff_error_count_le
#print axioms cutoffDensity_error
#print axioms nonseparating_sublinear
#print axioms below_sublinear
#print axioms simultaneous_sublinear
#print axioms fixed_shift_limit
#print axioms tendsto_shiftDensity
#print axioms tendsto_semiperfect_intersection
#print axioms shiftDensity_cutoff
#print axioms tendsto_cutoffDensity
#print axioms shiftDensity_zero_lower
#print axioms shiftDensity_lower
#print axioms fixed_shift_density

end Sidep.ShiftedDivisors
