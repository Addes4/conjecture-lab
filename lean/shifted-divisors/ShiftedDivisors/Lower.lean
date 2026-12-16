module

public import ShiftedDivisors.Coverage
public import ShiftedDivisors.DenseLower
public import ShiftedDivisors.RoughLower
public import ShiftedDivisors.Upper
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform lower bounds for shifted divisor sums

We count integers, not witnesses to a factorization. For `Z = X / 945` and
`Y = max A (Z / H)`, either the single choice `r = 1` suffices or the slice
`Y ≤ m < Y³` leaves room for the rough factors with cutoff `m³`. The same
products give negative shifts `r` and positive shifts `2r`.
-/

@[expose] public section

namespace Sidep.ShiftedDivisors

open Real

local notation "σ[" n "]" => (∑ d ∈ Nat.divisors (n : ℕ), d)

variable {X H Y Z : ℝ} {m n r : ℕ}

/-- The family in Lemma 5, with the real bound on the second factor. -/
def dense945Products (H : ℝ) (n : ℕ) : Prop :=
  oddAbundant n ∧ ∃ m r : ℕ, n = 945 * m * r ∧ TDense 11 m ∧ Rough 7 m ∧
    0 < r ∧ (r : ℝ) ≤ H ∧ (945 * m).Coprime r ∧ σ[945 * m] * (σ[r] - r) < r

theorem dense945Products_mul (dense : TDense 11 m) (rough : Rough 7 m)
    (bound : (r : ℝ) ≤ H) (gap : σ[945 * m] * (σ[r] - r) < r) :
    dense945Products H (945 * m * r) := by
  have pair := dense945_coveredPair dense rough gap
  exact ⟨pair.abundant.mul_odd pair.odd, m, r, rfl, dense, rough,
    (Nat.zero_le _).trans_lt gap, bound, pair.coprime, gap⟩

theorem dense945Products_one (dense : TDense 11 m) (rough : Rough 7 m) (hH : 1 ≤ H) :
    dense945Products H (945 * m) := by
  have bound : ((1 : ℕ) : ℝ) ≤ H := by simpa only [Nat.cast_one] using hH
  simpa only [Nat.mul_one] using dense945Products_mul dense rough bound (by simp)

theorem dense945Products.coveredProducts (product : dense945Products H n) :
    Split.coveredProducts ⌊H⌋₊ n := by
  obtain ⟨_, m, r, rfl, dense, rough, _, bound, _, gap⟩ := product
  exact dense945_coveredProducts_mul dense rough (Nat.le_floor bound) gap

private theorem rescale_log {c C L M : ℝ} (hc : 0 < c) (hZ : 0 ≤ Z)
    (positive : 0 < L) (comparison : L ≤ C * M) :
    c / C * Z / M ≤ c * Z / L := by
  rw [div_mul_eq_mul_div, div_div]
  exact div_le_div_of_nonneg_left (mul_nonneg hc.le hZ) positive comparison

namespace Lower

open DenseLower

/-! ## Two ways to produce distinct members of the family -/

theorem one_count (Z : ℝ) (hH : 1 ≤ H) :
    (denseRoughUpTo Z 11).card ≤ Split.count ⌊945 * Z⌋₊ (dense945Products H) := by
  rw [Split.count]
  refine Finset.card_le_card_of_injOn (fun m : ℕ => 945 * m) ?_
    (fun _ _ _ _ same => Nat.mul_left_cancel (by decide : 0 < 945) same)
  intro m member
  obtain ⟨bound, dense, rough⟩ := mem_denseRoughUpTo.mp member
  refine Split.mem_upTo.mpr ⟨Nat.mul_pos (by decide) dense.pos, Nat.le_floor ?_,
    dense945Products_one dense rough hH⟩
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left bound (by norm_num)

/-- The lower endpoint of the slice ensures `Z / m ≤ H`, including at equality. -/
theorem slice_subset (hH : 0 < H) (base : Z / H ≤ Y) :
    goodRoughProducts 945 Z (slice 11 Y (Y ^ 3)) ⊆
      Split.upTo ⌊945 * Z⌋₊ (dense945Products H) := by
  intro n member
  obtain ⟨m, hm, r, hr, rfl⟩ := mem_goodRoughProducts.mp member
  obtain ⟨lower, _, dense, rough⟩ := mem_slice.mp hm
  obtain ⟨bound, tail, gap⟩ := mem_goodRoughUpTo.mp hr
  have pos : (0 : ℝ) < m := Nat.cast_pos.mpr dense.pos
  have fits : (r : ℝ) ≤ H := by
    refine bound.trans ((div_le_iff₀ pos).mpr ?_)
    rw [mul_comm H (m : ℝ)]
    exact (div_le_iff₀ hH).mp (base.trans lower)
  refine Split.mem_upTo.mpr ⟨Nat.mul_pos (Nat.mul_pos (by decide) dense.pos) tail.pos,
    Nat.le_floor ?_, dense945Products_mul dense rough fits gap⟩
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_comm (m : ℝ) (r : ℝ)]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ pos).mp bound) (by norm_num)

/-! ## The absolute cutoff and the cost of replacing the window logarithm -/

noncomputable def A : ℝ := max (T ^ 8) (max (goodRoughThreshold 945 : ℝ) 4)

theorem A_bounds : T ^ 8 ≤ A ∧ (goodRoughThreshold 945 : ℝ) ≤ A ∧ 4 ≤ A := by
  unfold A
  exact ⟨le_max_left _ _, le_max_of_le_right (le_max_left _ _),
    le_max_of_le_right (le_max_right _ _)⟩

theorem log_pos_of_A (hY : A ≤ Y) : 0 < log Y :=
  log_pos ((by norm_num : (1 : ℝ) < 4).trans_le (A_bounds.2.2.trans hY))

noncomputable def logConstant : ℝ := max 1 (log A / log 2)

theorem logConstant_pos : 0 < logConstant :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem log_two_le (hH : 0 < H) (hX : H ≤ X) : log 2 ≤ log (2 * X / H) := by
  have ratio : 2 ≤ 2 * X / H :=
    (le_div_iff₀ hH).mpr (mul_le_mul_of_nonneg_left hX (by norm_num))
  exact log_le_log (by norm_num) ratio

theorem log_comparison (hH : 0 < H) (hX : H ≤ X) :
    log (max A (X / 945 / H)) ≤ logConstant * log (2 * X / H) := by
  have pos := hH.trans_le hX
  have two : 0 < log 2 := log_pos (by norm_num)
  have logs := log_two_le hH hX
  rcases le_total (X / 945 / H) A with small | large
  · rw [max_eq_left small]
    calc
      log A = log A / log 2 * log 2 := (div_mul_cancel₀ _ two.ne').symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) logs two.le logConstant_pos.le
  · rw [max_eq_right large]
    have le : X / 945 ≤ 2 * X :=
      (div_le_self pos.le (by norm_num : (1 : ℝ) ≤ 945)).trans
        (le_mul_of_one_le_left pos.le (by norm_num))
    exact (log_le_log (by positivity) (div_le_div_of_nonneg_right le hH.le)).trans
      (le_mul_of_one_le_left (two.trans_le logs).le (le_max_left _ _))

/-! ## The lower estimate at scale `Z` -/

private theorem one_lower (hZ : 2 ≤ Z) (hH : 1 ≤ H) (small : Z < Y ^ 15) :
    lowerConstant / 15 * Z / log Y ≤
      (Split.count ⌊945 * Z⌋₊ (dense945Products H) : ℝ) := by
  have big : 1 < Z := by linarith only [hZ]
  have pos := zero_lt_one.trans big
  have logs := log_le_log pos small.le
  rw [log_pow, Nat.cast_ofNat] at logs
  have count := denseRoughUpTo_card_lower hZ
  rw [← mul_div_assoc] at count
  exact (rescale_log lowerConstant_pos pos.le (log_pos big) logs).trans
    (count.trans (Nat.cast_le.mpr (one_count Z hH)))

private theorem slice_lower (hZ : 0 ≤ Z) (hH : 0 < H) (hY : A ≤ Y)
    (base : Z / H ≤ Y) (large : Y ^ 15 ≤ Z) :
    1 / 2 ^ 50 / (3 * (shiftFactor : ℝ)) * Z / log Y ≤
      (Split.count ⌊945 * Z⌋₊ (dense945Products H) : ℝ) := by
  let D := slice 11 Y (Y ^ 3)
  have dense (m : ℕ) (hm : m ∈ D) : TDense 11 m := (mem_slice.mp hm).2.2.1
  have cutoff (m : ℕ) (hm : m ∈ D) : (11 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have four := (A_bounds.2.2.trans hY).trans (mem_slice.mp hm).1
    exact (by norm_num : (11 : ℝ) ≤ 4 ^ 2).trans (pow_le_pow_left₀ (by norm_num) four 2)
  have threshold (m : ℕ) (hm : m ∈ D) : goodRoughThreshold 945 ≤ m :=
    Nat.cast_le.mp ((A_bounds.2.1.trans hY).trans (mem_slice.mp hm).1)
  have count := goodRoughProducts_card_lower (K := 945) (t := 11) (Z := Z) (D := D)
    (by decide) (by norm_num) dense cutoff threshold (fun _ hm => window_fits large hm)
  calc
    _ = 1 / 2 ^ 50 * Z * (1 / (3 * (shiftFactor : ℝ) * log Y)) := by
      rw [div_mul_eq_mul_div, div_div, mul_one_div]
    _ ≤ 1 / 2 ^ 50 * Z * (∑ m ∈ D, 1 / ((m : ℝ) * log m)) :=
      mul_le_mul_of_nonneg_left (weighted_window (A_bounds.1.trans hY)) (by positivity)
    _ ≤ ((goodRoughProducts 945 Z D).card : ℝ) := count
    _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card (slice_subset hH base))

noncomputable def baseConstant : ℝ :=
  min (lowerConstant / 15) (1 / 2 ^ 50 / (3 * (shiftFactor : ℝ)))

theorem baseConstant_pos : 0 < baseConstant := by
  have pos : (0 : ℝ) < shiftFactor := Nat.cast_pos.mpr shiftFactor_pos
  unfold baseConstant
  exact lt_min (div_pos lowerConstant_pos (by norm_num))
    (div_pos (by positivity) (mul_pos (by norm_num) pos))

theorem count_lower (hZ : 2 ≤ Z) (hH : 1 ≤ H) (hY : A ≤ Y) (base : Z / H ≤ Y) :
    baseConstant * Z / log Y ≤ (Split.count ⌊945 * Z⌋₊ (dense945Products H) : ℝ) := by
  have nonneg : 0 ≤ Z := by linarith only [hZ]
  have weaken {b c : ℝ} (le : b ≤ c) : b * Z / log Y ≤ c * Z / log Y :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right le nonneg) (log_pos_of_A hY).le
  unfold baseConstant
  by_cases small : Z < Y ^ 15
  · exact (weaken (min_le_left _ _)).trans (one_lower hZ hH small)
  · exact (weaken (min_le_right _ _)).trans
      (slice_lower nonneg (zero_lt_one.trans_le hH) hY base (not_lt.mp small))

end Lower

noncomputable def windowLowerConstant : ℝ := Lower.baseConstant / Lower.logConstant / 945

theorem windowLowerConstant_pos : 0 < windowLowerConstant :=
  div_pos (div_pos Lower.baseConstant_pos Lower.logConstant_pos) (by norm_num)

/-- Lemma 5. The cutoff `1890` and the constant are independent of the real width. -/
theorem dense945Products_count_lower (large : 1890 ≤ X) (hH : 1 ≤ H) (hX : H ≤ X) :
    windowLowerConstant * X / log (2 * X / H) ≤
      (Split.count ⌊X⌋₊ (dense945Products H) : ℝ) := by
  let Z := X / 945
  let Y := max Lower.A (Z / H)
  have hZ : 2 ≤ Z := by
    unfold Z
    linarith only [large]
  have hY : Lower.A ≤ Y := le_max_left _ _
  have base : Z / H ≤ Y := le_max_right _ _
  have count := Lower.count_lower hZ hH hY base
  have scale : 945 * Z = X := by
    unfold Z
    ring
  rw [scale] at count
  have logs : log Y ≤ Lower.logConstant * log (2 * X / H) :=
    Lower.log_comparison (zero_lt_one.trans_le hH) hX
  calc
    _ = Lower.baseConstant / Lower.logConstant * Z / log (2 * X / H) := by
      rw [windowLowerConstant, div_mul_eq_mul_div, mul_div_assoc _ X 945]
    _ ≤ Lower.baseConstant * Z / log Y :=
      rescale_log Lower.baseConstant_pos (by linarith only [hZ]) (Lower.log_pos_of_A hY) logs
    _ ≤ _ := count

theorem coveredProducts_count_lower (large : 1890 ≤ X) (hH : 1 ≤ H) (hX : H ≤ X) :
    windowLowerConstant * X / log (2 * X / H) ≤
      (Split.count ⌊X⌋₊ (Split.coveredProducts ⌊H⌋₊) : ℝ) := by
  have le : Split.count ⌊X⌋₊ (dense945Products H) ≤
      Split.count ⌊X⌋₊ (Split.coveredProducts ⌊H⌋₊) :=
    Split.count_le fun _ _ _ product => product.coveredProducts
  exact (dense945Products_count_lower large hH hX).trans (Nat.cast_le.mpr le)

/-! ## Theorem 2 -/

theorem window_lower (large : 1890 ≤ X) (hH : 1 ≤ H) (hX : H ≤ X) :
    windowLowerConstant * X / log (2 * X / H) ≤
      (Split.count ⌊X⌋₊ (Split.oddBelow ⌊H⌋₊) : ℝ) ∧
    windowLowerConstant * X / log (2 * X / H) ≤
      (Split.count ⌊X⌋₊ (Split.below ⌊H⌋₊) : ℝ) ∧
    windowLowerConstant * X / log (2 * X / H) ≤
      (Split.count ⌊X⌋₊ (Split.modular ⌊H⌋₊) : ℝ) := by
  have odd := (coveredProducts_count_lower large hH hX).trans
    (Nat.cast_le.mpr (Split.lower_counts ⌊X⌋₊ ⌊H⌋₊).1)
  obtain ⟨first, second, _⟩ := Split.window_counts ⌊X⌋₊ ⌊H⌋₊
  have below := odd.trans (Nat.cast_le.mpr first)
  exact ⟨odd, below, below.trans (Nat.cast_le.mpr second)⟩

/-- The chain `cX/log(2X/H) ≤ N_odd ≤ N ≤ B ≤ CX/log(2X/H)`. -/
theorem window_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ X H : ℝ, 1890 ≤ X → 1 ≤ H → H ≤ X →
      c * X / log (2 * X / H) ≤ (Split.count ⌊X⌋₊ (Split.oddBelow ⌊H⌋₊) : ℝ) ∧
      Split.count ⌊X⌋₊ (Split.oddBelow ⌊H⌋₊) ≤ Split.count ⌊X⌋₊ (Split.below ⌊H⌋₊) ∧
      Split.count ⌊X⌋₊ (Split.below ⌊H⌋₊) ≤ Split.count ⌊X⌋₊ (Split.modular ⌊H⌋₊) ∧
      (Split.count ⌊X⌋₊ (Split.modular ⌊H⌋₊) : ℝ) ≤ C * X / log (2 * X / H) := by
  refine ⟨windowLowerConstant, separationConstant, windowLowerConstant_pos,
    separationConstant_pos, ?_⟩
  intro X H large hH hX
  obtain ⟨first, second, _⟩ := Split.window_counts ⌊X⌋₊ ⌊H⌋₊
  exact ⟨(window_lower large hH hX).1, first, second, (window_upper hH hX).2.2⟩

/-! ## Theorem 6 -/

theorem log_half_width (hH : 0 < H) (hX : H ≤ X) :
    log (2 * X / (H / 2)) ≤ 2 * log (2 * X / H) := by
  have pos := hH.trans_le hX
  calc
    _ = log (4 * X / H) := by rw [div_div_eq_mul_div, show 2 * X * 2 = 4 * X by ring]
    _ = log 2 + log (2 * X / H) := by
      rw [show 4 * X / H = 2 * (2 * X / H) by ring, log_mul (by norm_num) (by positivity)]
    _ ≤ _ := by
      rw [two_mul (log (2 * X / H))]
      exact add_le_add (Lower.log_two_le hH hX) le_rfl

/-- The shift `2r` fits exactly because `⌊H/2⌋ = ⌊H⌋ / 2`. -/
theorem sharp_lower (large : 1890 ≤ X) (hH : 2 ≤ H) (hX : H ≤ X) :
    windowLowerConstant / 2 * X / log (2 * X / H) ≤
      (Split.count ⌊X⌋₊ (Split.sharp ⌊H⌋₊) : ℝ) := by
  have wide : 1 ≤ H / 2 := by linarith only [hH]
  have fits : H / 2 ≤ X := by linarith only [hH, hX]
  have covered := coveredProducts_count_lower large wide fits
  rw [Nat.floor_div_ofNat H 2] at covered
  have positive := (log_pos (by norm_num : (1 : ℝ) < 2)).trans_le
    (Lower.log_two_le (zero_lt_one.trans_le wide) fits)
  have logs := log_half_width (by linarith only [hH] : 0 < H) hX
  exact (rescale_log windowLowerConstant_pos (by linarith only [large] : 0 ≤ X)
    positive logs).trans (covered.trans (Nat.cast_le.mpr (Split.lower_counts ⌊X⌋₊ ⌊H⌋₊).2))

theorem productFailure_lower (large : 1890 ≤ X) (hH : 2 ≤ H) (hX : H ≤ X) :
    windowLowerConstant / 2 * X / log (2 * X / H) ≤
      (Split.count ⌊X⌋₊ (Split.productFailure ⌊H⌋₊) : ℝ) :=
  (sharp_lower large hH hX).trans (Nat.cast_le.mpr (Split.exception_counts ⌊X⌋₊ ⌊H⌋₊).1)

/-- Uniform upper bound on the union of all failures, with matching lower
bound already among odd abundant integers having `R_n(n+h) > 0 = D_n(h)`. -/
theorem positive_shift_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ X H : ℝ, 1 ≤ H → H ≤ X →
      (Split.count ⌊X⌋₊ (Split.productFailure ⌊H⌋₊) : ℝ) ≤ C * X / log (2 * X / H) ∧
      (1890 ≤ X → 2 ≤ H →
        c * X / log (2 * X / H) ≤ (Split.count ⌊X⌋₊ (Split.sharp ⌊H⌋₊) : ℝ) ∧
        Split.count ⌊X⌋₊ (Split.sharp ⌊H⌋₊) ≤ Split.count ⌊X⌋₊ (Split.productFailure ⌊H⌋₊)) := by
  refine ⟨windowLowerConstant / 2, separationConstant,
    div_pos windowLowerConstant_pos (by norm_num), separationConstant_pos, ?_⟩
  intro X H hH hX
  exact ⟨productFailure_upper hH hX, fun large wide =>
    ⟨sharp_lower large wide hX, (Split.exception_counts ⌊X⌋₊ ⌊H⌋₊).1⟩⟩

#print axioms dense945Products_one
#print axioms dense945Products.coveredProducts
#print axioms Lower.one_count
#print axioms Lower.slice_subset
#print axioms Lower.log_comparison
#print axioms Lower.count_lower
#print axioms windowLowerConstant_pos
#print axioms dense945Products_count_lower
#print axioms coveredProducts_count_lower
#print axioms window_lower
#print axioms window_bounds
#print axioms log_half_width
#print axioms sharp_lower
#print axioms productFailure_lower
#print axioms positive_shift_bounds

end Sidep.ShiftedDivisors
