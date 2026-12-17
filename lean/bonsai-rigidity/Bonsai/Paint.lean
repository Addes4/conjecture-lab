module

public import Bonsai.Records
public import Bonsai.Factor
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Ring

/-! From uniform labellings to the integral model.

For one distinguished vertex, paint the other vertices whose labels are
smaller. The comparison integral gives the probability of each complete
pattern of these colours. Summing over the unused colour at the distinguished
vertex lets us work on the same space of paintings for every vertex.

At a graft the new root contributes one vertex plus the visible part of its
children. Marks below the root contribute only when the root is painted.
These two recursions identify the integrand before any integration.
-/

@[expose] public section
noncomputable section
namespace Sidep.Bonsai
open Forest Finset
open scoped Classical

namespace Paint

/-! ### Finite product weights -/

def coin (y : ℝ) (b : Bool) : ℝ := if b = true then y else 1 - y

private theorem sum_coin (y : ℝ) : ∑ b, coin y b = 1 := by
  rw [Fintype.sum_bool]
  change y + (1 - y) = 1
  ring

section
variable {ι : Type} [Fintype ι]

def mass (y : ℝ) (c : ι → Bool) : ℝ := ∏ i, coin y (c i)

private theorem mass_formula (y : ℝ) (c : ι → Bool) :
    mass y c = y ^ (univ.filter fun i => c i = true).card *
      (1 - y) ^ (univ.filter fun i => ¬ c i = true).card := by
  unfold mass
  rw [← prod_filter_mul_prod_filter_not univ (fun i => c i = true)]
  congr 1
  · rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    exact ite_eq_left (mem_filter.mp hi).2
  · rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    exact ite_eq_right (mem_filter.mp hi).2

private theorem continuous_mass (c : ι → Bool) : Continuous (fun y => mass y c) := by
  simp_rw [mass_formula]
  exact (continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)

variable [DecidableEq ι]

/-- On the unit interval this is the mean for independent Bernoulli colours.
The finite-sum identities also hold at arbitrary real `y`. -/
def mean (y : ℝ) (f : (ι → Bool) → ℝ) : ℝ := ∑ c, mass y c * f c

theorem continuous_mean (f : (ι → Bool) → ℝ) : Continuous (fun y => mean y f) := by
  unfold mean
  exact continuous_finsetSum (f := fun c y => mass y c * f c) univ
    (fun c _ => (continuous_mass c).mul continuous_const)

theorem sum_mass (y : ℝ) : ∑ c : ι → Bool, mass y c = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun _ b => coin y b)]
  simp only [sum_coin, prod_const_one]

private theorem mean_const (y a : ℝ) : mean y (fun _ : ι → Bool => a) = a := by
  rw [mean, ← Finset.sum_mul, sum_mass, one_mul]

private theorem mean_add (y : ℝ) (f g : (ι → Bool) → ℝ) :
    mean y (fun c => f c + g c) = mean y f + mean y g := by
  simp only [mean, mul_add, sum_add_distrib]

private theorem mean_const_mul (y a : ℝ) (f : (ι → Bool) → ℝ) :
    mean y (fun c => a * f c) = a * mean y f := by
  unfold mean
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem mean_mul_const (y a : ℝ) (f : (ι → Bool) → ℝ) :
    mean y (fun c => f c * a) = mean y f * a := by
  simp only [mean, Finset.sum_mul, mul_assoc]

private theorem mean_sum {α : Type} [Fintype α] (y : ℝ) (f : (ι → Bool) → α → ℝ) :
    mean y (fun c => ∑ a, f c a) = ∑ a, mean y (fun c => f c a) := by
  unfold mean
  simp_rw [Finset.mul_sum]
  rw [sum_comm]

end

private theorem split_sum {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    (e : ι ≃ α × β) (w : ι → ℝ) (p : α → ℝ) (q : β → ℝ)
    (factor : ∀ i, w i = p (e i).1 * q (e i).2) (f : α → β → ℝ) :
    (∑ i, w i * f (e i).1 (e i).2) = ∑ a, p a * ∑ b, q b * f a b := by
  calc
    _ = ∑ z : α × β, p z.1 * (q z.2 * f z.1 z.2) :=
      Fintype.sum_equiv e _ _ fun i => by rw [factor i, mul_assoc]
    _ = _ := by simp only [Fintype.sum_prod_type, Finset.mul_sum]

def away {ι : Type} (v : ι) (c : ι → Bool) (a : {u // u ≠ v}) : Bool := c a.val

private theorem mean_away {ι : Type} [Fintype ι] [DecidableEq ι] (y : ℝ) (v : ι)
    (f : ({u // u ≠ v} → Bool) → ℝ) :
    mean y (fun c => f (away v c)) = mean y f := by
  calc
    _ = ∑ b, coin y b * mean y f :=
      split_sum (Equiv.funSplitAt v Bool) (mass y) (coin y) (mass y)
        (fun c => Fintype.prod_eq_mul_prod_subtype_ne (fun i => coin y (c i)) v)
        (fun _ => f)
    _ = _ := by rw [← Finset.sum_mul, sum_coin, one_mul]

private theorem mean_root (F : Forest) (y : ℝ) (f : Bool → (Vertex F → Bool) → ℝ) :
    mean y (fun c : Vertex (root F) → Bool => f (c none) (fun u => c (some u))) =
      y * mean y (f true) + (1 - y) * mean y (f false) := by
  let e : (Vertex (root F) → Bool) ≃ Bool × (Vertex F → Bool) :=
    Equiv.piOptionEquivProd (β := fun _ : Option (Vertex F) => Bool)
  calc
    _ = ∑ b, coin y b * mean y (f b) :=
      split_sum e (mass y) (coin y) (mass y)
        (fun c => Fintype.prod_option (α := Vertex F) (fun i => coin y (c i))) f
    _ = _ := Fintype.sum_bool (fun b => coin y b * mean y (f b))

private theorem mean_join (F G : Forest) (y : ℝ)
    (f : (Vertex F → Bool) → (Vertex G → Bool) → ℝ) :
    mean y (fun c : Vertex (join F G) → Bool =>
      f (fun u => c (Sum.inl u)) (fun u => c (Sum.inr u))) =
        mean y (fun a => mean y (f a)) := by
  let e : (Vertex (join F G) → Bool) ≃ (Vertex F → Bool) × (Vertex G → Bool) :=
    Equiv.sumArrowEquivProdArrow (Vertex F) (Vertex G) Bool
  exact split_sum e (mass y) (mass y) (mass y)
    (fun c => Fintype.prod_sum_type (α₁ := Vertex F) (α₂ := Vertex G)
      (fun i => coin y (c i))) f

/-! ### The law of all comparisons with one rank -/

variable {F : Forest}

def rankPaint (σ : Labelling F) (v u : Vertex F) : Bool := decide (σ u < σ v)

private theorem comparison_probability (v : Vertex F) (A B : Finset (Vertex F))
    (ha : v ∉ A) (hb : v ∉ B) (hd : Disjoint A B) :
    eventProbability F (fun σ => (∀ a ∈ A, σ a < σ v) ∧ (∀ b ∈ B, σ v < σ b)) =
      ∫ y in (0 : ℝ)..1, y ^ A.card * (1 - y) ^ B.card := by
  rw [← comparison_event_integral (card_vertex F) A B v ha hb hd,
    eventProbability_eq_count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply congrArg (fun n : ℕ => (n : ℝ) / ((order F).factorial : ℝ))
  apply Finset.card_equiv (Equiv.refl _)
  intro σ
  simp

/-- Exact pattern probabilities, with no colour prescribed for `v` itself. -/
theorem rankPaint_probability (v : Vertex F) (t : {u // u ≠ v} → Bool) :
    eventProbability F (fun σ => away v (rankPaint σ v) = t) =
      ∫ y in (0 : ℝ)..1, mass y t := by
  let low := univ.filter fun a => t a = true
  let high := univ.filter fun a => ¬ t a = true
  let incl : {u // u ≠ v} ↪ Vertex F := ⟨Subtype.val, Subtype.val_injective⟩
  have outside (s : Finset {u // u ≠ v}) : v ∉ s.map incl := by
    intro h
    obtain ⟨a, _, ha⟩ := mem_map.mp h
    exact a.property ha
  have disjoint : Disjoint (low.map incl) (high.map incl) :=
    (Finset.disjoint_map incl).mpr (disjoint_filter_filter_not _ _ _)
  have comparisons (σ : Labelling F) :
      away v (rankPaint σ v) = t ↔
        (∀ a ∈ low.map incl, σ a < σ v) ∧ (∀ a ∈ high.map incl, σ v < σ a) := by
    rw [forall_mem_map, forall_mem_map]
    constructor
    · intro h
      have bit (a : {u // u ≠ v}) : t a = true ↔ σ a.val < σ v := by
        simp only [← h, away, rankPaint, decide_eq_true_eq]
      refine ⟨fun a ha => (bit a).mp (mem_filter.mp ha).2, ?_⟩
      intro a ha
      have notLower := mt (bit a).mpr (mem_filter.mp ha).2
      exact lt_of_le_of_ne (le_of_not_gt notLower) (σ.injective.ne a.property.symm)
    · rintro ⟨below, above⟩
      funext a
      cases h : t a with
      | false =>
        have hi : σ v < σ a.val := above a (mem_filter.mpr ⟨mem_univ _, by simp [h]⟩)
        simp [away, rankPaint, not_lt_of_ge hi.le]
      | true =>
        have lo : σ a.val < σ v := below a (mem_filter.mpr ⟨mem_univ _, h⟩)
        simp [away, rankPaint, lo]
  simp_rw [comparisons]
  rw [comparison_probability v _ _ (outside low) (outside high) disjoint, card_map, card_map]
  simp only [mass_formula, low, high]

private theorem mean_by_events {α : Type} [Fintype α] (X : Labelling F → α) (f : α → ℝ) :
    uniformMean F (fun σ => f (X σ)) =
      ∑ a, eventProbability F (fun σ => X σ = a) * f a := by
  let part (σ : Labelling F) (a : α) := @ite ℝ (X σ = a) (Classical.propDecidable _) 1 0
  calc
    _ = uniformMean F (fun σ => ∑ a, part σ a * f a) := by
      apply congrArg (uniformMean F)
      funext σ
      rw [sum_eq_single_of_mem (X σ) (mem_univ _)]
      · simp [part]
      · intro a _ ne
        simp [part, Ne.symm ne]
    _ = _ := by
      rw [uniformMean_sum]
      apply sum_congr rfl
      intro a _
      unfold part eventProbability uniformMean
      rw [div_mul_eq_mul_div, Finset.sum_mul]

private theorem rank_mean (v : Vertex F) (f : ({u // u ≠ v} → Bool) → ℝ) :
    uniformMean F (fun σ => f (away v (rankPaint σ v))) =
      ∫ y in (0 : ℝ)..1, mean y f := by
  rw [mean_by_events (fun σ => away v (rankPaint σ v)) f]
  unfold mean
  rw [intervalIntegral.integral_finsetSum (f := fun c y => mass y c * f c)
    (fun c _ => ((continuous_mass c).mul continuous_const).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro c _
  rw [rankPaint_probability, intervalIntegral.integral_mul_const]

/-- A statistic insensitive to the distinguished colour can use a full
painting, since that colour sums out with weight `y + (1 - y)`. -/
theorem uniformMean_rankPaint (v : Vertex F) (g : (Vertex F → Bool) → ℝ)
    (ignore : ∀ c d : Vertex F → Bool, (∀ u, u ≠ v → c u = d u) → g c = g d) :
    uniformMean F (fun σ => g (rankPaint σ v)) = ∫ y in (0 : ℝ)..1, mean y g := by
  let f (t : {u // u ≠ v} → Bool) :=
    g (fun u => if h : u = v then false else t ⟨u, h⟩)
  have extend (c : Vertex F → Bool) : g c = f (away v c) := by
    apply ignore
    intro u hu
    simp [hu, away]
  rw [show g = (fun c => f (away v c)) from funext extend]
  simp_rw [mean_away]
  exact rank_mean v f

/-! ### Deterministic path counts -/

def through (F : Forest) (ok : Vertex F → Prop) (w : Vertex F) : Prop :=
  ∀ u, Ancestor F u w → ok u

def hit (p : Prop) : ℕ := if p then 1 else 0

private theorem hit_true : hit True = 1 := by simp [hit]
private theorem hit_false : hit False = 0 := by simp [hit]

/-- Visible vertices have a painted inclusive ancestor path. -/
def visible (F : Forest) (c : Vertex F → Bool) : ℕ :=
  ∑ w, hit (through F (fun u => c u = true) w)

/-- The path must contain `v`; every other vertex on it must be painted. -/
def claimed (F : Forest) (c : Vertex F → Bool) (v : Vertex F) : ℕ :=
  ∑ w, hit (Ancestor F v w ∧ through F (fun u => u = v ∨ c u = true) w)

def value (x : ℝ) (k : ℕ) : ℝ := if 0 < k then x ^ k else 0

def total (F : Forest) (x : ℝ) (c : Vertex F → Bool) : ℝ :=
  ∑ v, value x (claimed F c v)

private theorem claimed_congr (v : Vertex F) {c d : Vertex F → Bool}
    (h : ∀ u, u ≠ v → c u = d u) : claimed F c v = claimed F d v := by
  have same : (fun u => u = v ∨ c u = true) = (fun u => u = v ∨ d u = true) := by
    funext u
    by_cases hu : u = v
    · simp [hu]
    · rw [h u hu]
  unfold claimed
  rw [same]

theorem claimed_rankPaint (σ : Labelling F) (v : Vertex F) :
    claimed F (rankPaint σ v) v = (component σ v).card := by
  have path : (fun u => u = v ∨ rankPaint σ v u = true) = (fun u => σ u ≤ σ v) := by
    funext u
    apply propext
    simp only [rankPaint, decide_eq_true_eq, le_iff_lt_or_eq, σ.injective.eq_iff]
    exact or_comm
  unfold claimed
  rw [path]
  change (∑ w, hit (IsPeak σ v w)) = (component σ v).card
  rw [Finset.card_eq_sum_ite (subset_univ (component σ v))]
  apply sum_congr rfl
  intro w _
  by_cases h : IsPeak σ v w <;> simp [hit, h]

theorem vertex_integral (v : Vertex F) (x : ℝ) :
    uniformMean F (fun σ => value x (component σ v).card) =
      ∫ y in (0 : ℝ)..1, mean y (fun c => value x (claimed F c v)) := by
  simp_rw [← claimed_rankPaint]
  apply uniformMean_rankPaint v (fun c => value x (claimed F c v))
  intro c d h
  rw [claimed_congr v h]

private theorem through_none (F : Forest) (ok : Vertex (root F) → Prop) :
    through (root F) ok none ↔ ok none := by
  refine ⟨fun h => h none (ancestor_refl _ _), ?_⟩
  intro h u hu
  cases u with
  | none => exact h
  | some => exact False.elim hu

private theorem through_some (F : Forest) (ok : Vertex (root F) → Prop) (w : Vertex F) :
    through (root F) ok (some w) ↔ ok none ∧ through F (fun u => ok (some u)) w := by
  refine ⟨fun h => ⟨h none True.intro, fun u hu => h (some u) hu⟩, ?_⟩
  intro h u hu
  cases u with
  | none => exact h.1
  | some u => exact h.2 u hu

private theorem through_inl (F G : Forest) (ok : Vertex (join F G) → Prop) (w : Vertex F) :
    through (join F G) ok (Sum.inl w) ↔ through F (fun u => ok (Sum.inl u)) w := by
  refine ⟨fun h u hu => h (Sum.inl u) hu, ?_⟩
  intro h u hu
  cases u with
  | inl u => exact h u hu
  | inr => exact False.elim hu

private theorem through_inr (F G : Forest) (ok : Vertex (join F G) → Prop) (w : Vertex G) :
    through (join F G) ok (Sum.inr w) ↔ through G (fun u => ok (Sum.inr u)) w := by
  refine ⟨fun h u hu => h (Sum.inr u) hu, ?_⟩
  intro h u hu
  cases u with
  | inl => exact False.elim hu
  | inr u => exact h u hu

private theorem sum_empty_vertices {M : Type} [AddCommMonoid M] (f : Vertex empty → M) :
    (∑ w, f w) = 0 := by
  apply sum_eq_zero
  intro w _
  exact nomatch w

private theorem sum_root {M : Type} [AddCommMonoid M] (f : Vertex (root F) → M) :
    (∑ w, f w) = f none + ∑ w : Vertex F, f (some w) :=
  Fintype.sum_option (α := Vertex F) f

private theorem sum_join {G : Forest} {M : Type} [AddCommMonoid M] (f : Vertex (join F G) → M) :
    (∑ w, f w) = (∑ w : Vertex F, f (Sum.inl w)) + ∑ w : Vertex G, f (Sum.inr w) :=
  Fintype.sum_sum_type (α₁ := Vertex F) (α₂ := Vertex G) f

private theorem visible_root (F : Forest) (c : Vertex (root F) → Bool) :
    visible (root F) c = if c none = true then 1 + visible F (fun u => c (some u)) else 0 := by
  unfold visible
  rw [sum_root]
  cases h : c none <;> simp [through_none, through_some, hit_true, hit_false, h]

private theorem visible_join (F G : Forest) (c : Vertex (join F G) → Bool) :
    visible (join F G) c =
      visible F (fun u => c (Sum.inl u)) + visible G (fun u => c (Sum.inr u)) := by
  unfold visible
  rw [sum_join]
  simp only [through_inl, through_inr]

private theorem claimed_none (F : Forest) (c : Vertex (root F) → Bool) :
    claimed (root F) c none = 1 + visible F (fun u => c (some u)) := by
  unfold claimed visible
  rw [sum_root]
  have root_ok : ((none : Vertex (root F)) = none ∨ c none = true) := Or.inl rfl
  simp [Ancestor, through_none, through_some]
  apply congrArg₂ Nat.add
  · exact (congrArg hit (propext (iff_true_intro root_ok))).trans hit_true
  · apply sum_congr rfl
    intro w _
    exact congrArg hit (propext ⟨And.right, fun h => ⟨root_ok, h⟩⟩)

private theorem claimed_some (F : Forest) (c : Vertex (root F) → Bool) (v : Vertex F) :
    claimed (root F) c (some v) =
      if c none = true then claimed F (fun u => c (some u)) v else 0 := by
  unfold claimed
  rw [sum_root]
  cases h : c none <;> simp [Ancestor, through_some, hit_false, h]
  have same : (fun u : Vertex F => (some u : Vertex (root F)) = some v ∨ c (some u) = true) =
      (fun u : Vertex F => u = v ∨ c (some u) = true) := by
    funext u
    exact propext (or_congr ⟨Option.some.inj, congrArg some⟩ Iff.rfl)
  exact congrArg (fun ok : Vertex F → Prop =>
    ∑ w, hit (Ancestor F v w ∧ through F ok w)) same

private theorem claimed_inl (F G : Forest) (c : Vertex (join F G) → Bool) (v : Vertex F) :
    claimed (join F G) c (Sum.inl v) = claimed F (fun u => c (Sum.inl u)) v := by
  unfold claimed
  rw [sum_join]
  simp [Ancestor, through_inl, hit_false]
  have same : (fun u : Vertex F =>
      (Sum.inl u : Vertex (join F G)) = Sum.inl v ∨ c (Sum.inl u) = true) =
      (fun u : Vertex F => u = v ∨ c (Sum.inl u) = true) := by
    funext u
    exact propext (or_congr ⟨Sum.inl.inj, congrArg Sum.inl⟩ Iff.rfl)
  exact congrArg (fun ok : Vertex F → Prop =>
    ∑ w, hit (Ancestor F v w ∧ through F ok w)) same

private theorem claimed_inr (F G : Forest) (c : Vertex (join F G) → Bool) (v : Vertex G) :
    claimed (join F G) c (Sum.inr v) = claimed G (fun u => c (Sum.inr u)) v := by
  unfold claimed
  rw [sum_join]
  simp [Ancestor, through_inr, hit_false]
  have same : (fun u : Vertex G =>
      (Sum.inr u : Vertex (join F G)) = Sum.inr v ∨ c (Sum.inr u) = true) =
      (fun u : Vertex G => u = v ∨ c (Sum.inr u) = true) := by
    funext u
    exact propext (or_congr ⟨Sum.inr.inj, congrArg Sum.inr⟩ Iff.rfl)
  exact congrArg (fun ok : Vertex G → Prop =>
    ∑ w, hit (Ancestor G v w ∧ through G ok w)) same

private theorem value_zero (x : ℝ) : value x 0 = 0 := by simp [value]

private theorem value_one_add (x : ℝ) (n : ℕ) : value x (1 + n) = x * x ^ n := by
  rw [value, ite_eq_left (Nat.add_pos_left Nat.one_pos n), pow_add, pow_one]

private theorem total_root (F : Forest) (x : ℝ) (c : Vertex (root F) → Bool) :
    total (root F) x c =
      x * x ^ visible F (fun u => c (some u)) +
        (if c none = true then total F x (fun u => c (some u)) else 0) := by
  unfold total
  rw [sum_root, claimed_none, value_one_add]
  cases h : c none <;> simp [claimed_some, h, value_zero]

private theorem total_join (F G : Forest) (x : ℝ) (c : Vertex (join F G) → Bool) :
    total (join F G) x c =
      total F x (fun u => c (Sum.inl u)) + total G x (fun u => c (Sum.inr u)) := by
  unfold total
  rw [sum_join]
  simp only [claimed_inl, claimed_inr]

/-! ### Averaged recursions -/

theorem cluster_mean (F : Forest) (x y : ℝ) :
    mean y (fun c => x ^ visible F c) = cluster x y F := by
  induction F with
  | empty => simp only [visible, sum_empty_vertices, pow_zero, mean_const, cluster]
  | root F ih =>
    simp_rw [visible_root]
    rw [mean_root F y (fun b c => x ^ (if b = true then 1 + visible F c else 0))]
    simp [pow_add, mean_const_mul, mean_const, ih, cluster]
    ring
  | join F G left right =>
    simp_rw [visible_join, pow_add]
    rw [mean_join F G y (fun a b => x ^ visible F a * x ^ visible G b)]
    simp only [mean_const_mul, mean_mul_const, left, right, cluster]

theorem mark_mean (F : Forest) (x y : ℝ) :
    mean y (fun c => total F x c) = mark x y F - mark 0 y F := by
  induction F with
  | empty => simp only [total, sum_empty_vertices, mean_const, mark, sub_self]
  | root F ih =>
    simp_rw [total_root]
    rw [mean_root F y (fun b c =>
      x * x ^ visible F c + (if b = true then total F x c else 0))]
    simp [mean_add, mean_const_mul, cluster_mean, ih, mark]
    ring
  | join F G left right =>
    simp_rw [total_join]
    rw [mean_join F G y (fun a b => total F x a + total G x b)]
    simp only [mean_add, mean_const, left, right, mark]
    ring

private theorem continuous_mark (F : Forest) (x : ℝ) : Continuous (fun y => mark x y F) := by
  induction F with
  | empty =>
    simp only [mark]
    exact continuous_const
  | root F ih =>
    have hc : Continuous (fun y => cluster x y F) := by
      simp_rw [← cluster_mean]
      exact continuous_mean (fun c => x ^ visible F c)
    exact ((continuous_const.mul hc).sub continuous_const).add (continuous_id.mul ih)
  | join F G left right => exact left.add right

private theorem sum_means (F : Forest) (x y : ℝ) :
    (∑ v : Vertex F, mean y (fun c => value x (claimed F c v))) = mark x y F - mark 0 y F := by
  rw [← mean_sum y (fun c v => value x (claimed F c v))]
  exact mark_mean F x y

end Paint

/-- The finite, uniform record-cut expectation agrees with the grafting
integral at every real argument, including zero and the empty forest. -/
theorem recordExpectation_eq_expectation (F : Forest) (x : ℝ) :
    recordExpectation F x = expectation F x := by
  have point (σ : Labelling F) :
      (∑ v ∈ records σ, x ^ (component σ v).card) =
        ∑ v, Paint.value x (component σ v).card := by
    rw [records, sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases h : IsRecord σ v
    · rw [ite_eq_left h, Paint.value, ite_eq_left (component_pos_iff.mpr h)]
    · rw [ite_eq_right h, Paint.value, ite_eq_right (mt component_pos_iff.mp h)]
  rw [recordExpectation_eq_mean]
  simp_rw [point, uniformMean_sum, Paint.vertex_integral]
  rw [← intervalIntegral.integral_finsetSum
    (f := fun (v : Vertex F) y => Paint.mean y (fun c => Paint.value x (Paint.claimed F c v)))
    (fun v _ => (Paint.continuous_mean
      (fun c => Paint.value x (Paint.claimed F c v))).intervalIntegrable _ _)]
  simp_rw [Paint.sum_means]
  unfold expectation centered
  exact intervalIntegral.integral_sub ((Paint.continuous_mark F x).intervalIntegrable _ _)
    ((Paint.continuous_mark F 0).intervalIntegrable _ _)

/-! ### Recovering the coefficients and transferring the near pairs -/

open Polynomial

def recordPolynomial (F : Forest) : ℝ[X] :=
  ∑ k ∈ range (order F + 1), C (expectedCount F k) * X ^ k

theorem eval_recordPolynomial (F : Forest) (x : ℝ) :
    (recordPolynomial F).eval x = expectation F x := by
  rw [← recordExpectation_eq_expectation]
  simp only [recordPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    recordExpectation]

theorem coeff_recordPolynomial (F : Forest) (k : ℕ) :
    (recordPolynomial F).coeff k = expectedCount F k := by
  simp only [recordPolynomial, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq]
  by_cases hk : k ∈ range (order F + 1)
  · exact ite_eq_left hk
  · rw [ite_eq_right hk]
    have hlt : order F < k := lt_of_not_ge fun h => hk (mem_range.mpr (Nat.lt_succ_of_le h))
    exact (expectedCount_of_order_lt hlt).symm

theorem expectation_eq_iff_expectedCount_eq {F G : Forest} :
    expectation F = expectation G ↔ expectedCount F = expectedCount G := by
  constructor
  · intro h
    have poly : recordPolynomial F = recordPolynomial G := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).mono
      intro x _
      change (recordPolynomial F).eval x = (recordPolynomial G).eval x
      rw [eval_recordPolynomial, eval_recordPolynomial, h]
    funext k
    rw [← coeff_recordPolynomial, ← coeff_recordPolynomial, poly]
  · intro h
    funext x
    simp only [← recordExpectation_eq_expectation, recordExpectation,
      order_eq_of_expectedCount_eq h, h]

theorem pair_recordExpectation_difference (j : ℕ) (x : ℝ) :
    recordExpectation (pair j).1 x - recordExpectation (pair j).2 x =
      ((j.factorial : ℝ)^2 / (2 * ((2*j+1).factorial : ℝ))) * (x^2 - 2*x) := by
  rw [recordExpectation_eq_expectation, recordExpectation_eq_expectation, pair_difference]

/-- The actual expected numbers differ only at component sizes one and two. -/
theorem pair_expectedCount_difference (j k : ℕ) :
    expectedCount (pair j).1 k - expectedCount (pair j).2 k =
      ((j.factorial : ℝ)^2 / (2 * ((2*j+1).factorial : ℝ))) *
        ((if k = 2 then 1 else 0) - (if k = 1 then 2 else 0)) := by
  let a := (j.factorial : ℝ)^2 / (2 * ((2*j+1).factorial : ℝ))
  have poly : recordPolynomial (pair j).1 - recordPolynomial (pair j).2 =
      C a * (X ^ 2 - C (2 : ℝ) * X) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).mono
    intro x _
    change Polynomial.eval x _ = Polynomial.eval x _
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_recordPolynomial]
    exact pair_difference j x
  rw [← coeff_recordPolynomial, ← coeff_recordPolynomial, ← coeff_sub, poly, coeff_C_mul,
    coeff_sub, coeff_X_pow, coeff_C_mul_X]

theorem pair_not_isomorphic (j : ℕ) : ¬ Isomorphic (pair j).1 (pair j).2 :=
  fun iso => pair_distinct j
    (congrFun (expectation_eq_iff_expectedCount_eq.mpr iso.expectedCount_eq) 1)

/-- At every positive index both entries are trees of the same order, with
no ancestry-preserving bijection between them. -/
theorem pair_trees {j : ℕ} (hj : 0 < j) :
    (∃ A B : Forest, (pair j).1 = root A ∧ (pair j).2 = root B) ∧
    order (pair j).1 = order (pair j).2 ∧ ¬ Isomorphic (pair j).1 (pair j).2 := by
  refine ⟨?_, Nat.add_right_cancel ((pair_order j).1.trans (pair_order j).2.symm),
    pair_not_isomorphic j⟩
  cases j with
  | zero => exact (Nat.lt_irrefl _ hj).elim
  | succ j =>
    exact ⟨join (pair j).1 (root (pair j).2), join (pair j).2 (root (pair j).1), rfl, rfl⟩

end Sidep.Bonsai
