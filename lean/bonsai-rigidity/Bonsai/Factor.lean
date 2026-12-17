module

public import Bonsai.Pairs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-! Burghart's subtree polynomial and reconstruction of unordered rooted forests.
The outside indeterminate is `s`; coefficients are polynomials in `t`.
See F. Burghart, Electronic Journal of Combinatorics 31 (2024), P4.37,
doi:10.37236/11975, and Section 2 of the manuscript.
-/

@[expose] public section
noncomputable section
namespace Sidep.Bonsai
open Forest Polynomial

/-- The laws for disjoint union of forests, also applicable inside a graft.
In particular `join` is commutative but not idempotent: repetitions count. -/
inductive ForestIso : Forest → Forest → Prop where
  | refl (forest) : ForestIso forest forest
  | symm {first second} : ForestIso first second → ForestIso second first
  | trans {first middle last} :
      ForestIso first middle → ForestIso middle last → ForestIso first last
  | root {first second} : ForestIso first second → ForestIso (root first) (root second)
  | join {first second third fourth} : ForestIso first second → ForestIso third fourth →
      ForestIso (join first third) (join second fourth)
  | join_empty (forest) : ForestIso (join forest empty) forest
  | join_comm (first second) : ForestIso (join first second) (join second first)
  | join_assoc (first second third) :
      ForestIso (join (join first second) third) (join first (join second third))

theorem ForestIso.empty_join (forest : Forest) : ForestIso (Forest.join empty forest) forest :=
  (ForestIso.join_comm _ _).trans (.join_empty _)

theorem forestIso_equivalence : Equivalence ForestIso :=
  ⟨ForestIso.refl, ForestIso.symm, ForestIso.trans⟩

/-- Burghart's `S` (Section 2 of the manuscript), in `ℚ[t][s]`. -/
def subtreePoly : Forest → Polynomial (Polynomial ℚ)
  | empty => 1
  | root children => C X + X * subtreePoly children
  | join first second => subtreePoly first * subtreePoly second

theorem ForestIso.subtreePoly_eq {first second : Forest} (iso : ForestIso first second) :
    subtreePoly first = subtreePoly second := by
  induction iso with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | root _ ih => rw [subtreePoly, subtreePoly, ih]
  | join _ _ left right => rw [subtreePoly, subtreePoly, left, right]
  | join_empty => exact mul_one _
  | join_comm => exact mul_comm _ _
  | join_assoc => exact mul_assoc _ _ _

/-- The specialization used for the component generating functions in `Pairs`. -/
theorem subtreePoly_cluster (forest : Forest) (x y : ℝ) :
    (subtreePoly forest).eval₂ (eval₂RingHom (algebraMap ℚ ℝ) (1 - y)) (x * y) =
      cluster x y forest := by
  induction forest with
  | empty => exact eval₂_one _ _
  | root children ih =>
    rw [subtreePoly, eval₂_add, eval₂_C, coe_eval₂RingHom, eval₂_X, eval₂_mul, eval₂_X, ih,
      cluster]
  | join first second left right =>
    rw [subtreePoly, eval₂_mul, left, right, cluster]

theorem ForestIso.cluster_eq {first second : Forest} (iso : ForestIso first second) (x y : ℝ) :
    cluster x y first = cluster x y second := by
  rw [← subtreePoly_cluster, ← subtreePoly_cluster, iso.subtreePoly_eq]

theorem ForestIso.mark_eq {first second : Forest} (iso : ForestIso first second) (x y : ℝ) :
    mark x y first = mark x y second := by
  induction iso with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | root children ih => rw [mark, mark, children.cluster_eq, ih]
  | join _ _ left right => rw [mark, mark, left, right]
  | join_empty => exact add_zero _
  | join_comm => exact add_comm _ _
  | join_assoc => exact add_assoc _ _ _

theorem ForestIso.expectation_eq {first second : Forest} (iso : ForestIso first second) (x : ℝ) :
    expectation first x = expectation second x := by
  unfold expectation centered
  simp_rw [iso.mark_eq]

/-- The different values proved in `Pairs` rule out structural isomorphism. -/
theorem pair_not_forestIso (j : ℕ) : ¬ ForestIso (pair j).1 (pair j).2 :=
  fun iso => pair_distinct j (iso.expectation_eq 1)

theorem subtreePoly_monic (forest : Forest) : (subtreePoly forest).Monic := by
  induction forest with
  | empty => exact monic_one
  | root children ih =>
    apply (monic_X.mul ih).add_of_right
    apply lt_of_le_of_lt degree_C_le
    rw [← natDegree_pos_iff_degree_pos, natDegree_X_mul ih.ne_zero]
    exact Nat.succ_pos _
  | join first second left right => exact left.mul right

/-- Setting `t = 0` leaves just the full forest, with exponent its order. -/
theorem subtreePoly_mod_t (forest : Forest) :
    (subtreePoly forest).map constantCoeff = (X : ℚ[X]) ^ order forest := by
  induction forest with
  | empty => rw [subtreePoly, Polynomial.map_one, order, pow_zero]
  | root children ih =>
    rw [subtreePoly, Polynomial.map_add, map_C, constantCoeff_apply, coeff_X_zero, C_0, zero_add,
      Polynomial.map_mul, map_X, ih, order, pow_add, pow_one]
  | join first second left right =>
    rw [subtreePoly, Polynomial.map_mul, left, right, order, pow_add]

theorem subtreePoly_natDegree (forest : Forest) :
    (subtreePoly forest).natDegree = order forest := by
  rw [← (subtreePoly_monic forest).natDegree_map (constantCoeff : ℚ[X] →+* ℚ),
    subtreePoly_mod_t, natDegree_X_pow]

theorem ForestIso.order_eq {first second : Forest} (iso : ForestIso first second) :
    order first = order second := by
  rw [← subtreePoly_natDegree, ← subtreePoly_natDegree, iso.subtreePoly_eq]

theorem subtreePoly_root_coeff_zero (children : Forest) :
    (subtreePoly (root children)).coeff 0 = X := by
  rw [subtreePoly, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]

/-- All coefficients below the leading term vanish modulo `t`; the
constant coefficient `t` does not vanish modulo `t²`. -/
theorem subtreePoly_root_eisenstein (children : Forest) :
    (subtreePoly (root children)).IsEisensteinAt (Ideal.span {(X : ℚ[X])}) := by
  apply (subtreePoly_monic _).isEisensteinAt_of_mem_of_notMem
    (Ideal.span_singleton_ne_top not_isUnit_X)
  · intro i smaller
    rw [subtreePoly_natDegree] at smaller
    rw [Ideal.mem_span_singleton, X_dvd_iff, ← constantCoeff_apply, ← coeff_map,
      subtreePoly_mod_t, coeff_X_pow, ite_eq_right smaller.ne]
  · rw [subtreePoly_root_coeff_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    apply not_dvd_of_natDegree_lt X_ne_zero
    rw [natDegree_X_pow, natDegree_X]
    decide

theorem subtreePoly_root_irreducible (children : Forest) :
    Irreducible (subtreePoly (root children)) := by
  apply (subtreePoly_root_eisenstein children).irreducible
    ((Ideal.span_singleton_prime X_ne_zero).mpr prime_X) (subtreePoly_monic _).isPrimitive
  rw [subtreePoly_natDegree, order]
  exact Nat.add_pos_left Nat.one_pos _

theorem subtreePoly_root_prime (children : Forest) : Prime (subtreePoly (root children)) :=
  (subtreePoly_root_irreducible children).prime

theorem subtreePoly_eq_one_iff {forest : Forest} :
    subtreePoly forest = 1 ↔ ForestIso forest empty := by
  refine ⟨fun equal => ?_, fun iso => iso.subtreePoly_eq⟩
  have zero : order forest = 0 := by
    rw [← subtreePoly_natDegree, equal, natDegree_one]
  clear equal
  induction forest with
  | empty => exact .refl _
  | root children => simp [order] at zero
  | join first second left right =>
    obtain ⟨firstZero, secondZero⟩ := Nat.add_eq_zero_iff.mp zero
    exact (ForestIso.join (left firstZero) (right secondZero)).trans (.join_empty _)

/-- A tree factor selects one actual component. Monicity rules out unit
multiples; cancelling the graft then identifies the two child polynomials. -/
private theorem extract_root {children forest : Forest}
    (divides : subtreePoly (root children) ∣ subtreePoly forest) :
    ∃ other rest, ForestIso forest (join (root other) rest) ∧
      subtreePoly children = subtreePoly other := by
  induction forest with
  | empty =>
    exact ((subtreePoly_root_prime children).not_isUnit (isUnit_of_dvd_one divides)).elim
  | root other =>
    have assoc := (subtreePoly_root_irreducible children).associated_of_dvd
      (subtreePoly_root_irreducible other) divides
    have equal := eq_of_monic_of_associated (subtreePoly_monic _) (subtreePoly_monic _) assoc
    rw [subtreePoly, subtreePoly] at equal
    exact ⟨other, empty, (ForestIso.join_empty _).symm,
      mul_left_cancel₀ X_ne_zero (add_left_cancel equal)⟩
  | join first second left right =>
    change subtreePoly (root children) ∣ subtreePoly first * subtreePoly second at divides
    rcases (subtreePoly_root_prime children).dvd_or_dvd divides with inFirst | inSecond
    · obtain ⟨other, rest, split, equal⟩ := left inFirst
      exact ⟨other, join rest second,
        (ForestIso.join split (.refl _)).trans (.join_assoc _ _ _), equal⟩
    · obtain ⟨other, rest, split, equal⟩ := right inSecond
      exact ⟨other, join rest first, (ForestIso.join_comm _ _).trans
        ((ForestIso.join split (.refl _)).trans (.join_assoc _ _ _)), equal⟩

private theorem iso_of_split {first second : Forest}
    (split : ∃ rest, ForestIso second (join first rest))
    (equal : subtreePoly first = subtreePoly second) : ForestIso first second := by
  obtain ⟨rest, parts⟩ := split
  have unit : subtreePoly rest = 1 := by
    apply mul_left_cancel₀ (subtreePoly_monic first).ne_zero
    rw [mul_one]
    exact parts.subtreePoly_eq.symm.trans equal.symm
  have remove := ForestIso.join (.refl first) (subtreePoly_eq_one_iff.mp unit)
  exact (parts.trans (remove.trans (.join_empty _))).symm

/-- Divisibility detects exactly the subcollections of whole components,
with multiplicity. Each step removes the matched factor before recurring. -/
theorem subtreePoly_dvd_iff {part whole : Forest} :
    subtreePoly part ∣ subtreePoly whole ↔ ∃ rest, ForestIso whole (join part rest) := by
  constructor
  · intro divides
    induction part generalizing whole with
    | empty => exact ⟨whole, (ForestIso.empty_join _).symm⟩
    | root children ih =>
      obtain ⟨other, rest, split, equal⟩ := extract_root divides
      have matching := iso_of_split (ih (dvd_of_eq equal)) equal
      exact ⟨rest, split.trans (.join (.root matching.symm) (.refl _))⟩
    | join first second left right =>
      rw [subtreePoly] at divides
      obtain ⟨remaining, firstSplit⟩ := left ((dvd_mul_right _ _).trans divides)
      rw [firstSplit.subtreePoly_eq, subtreePoly,
        mul_dvd_mul_iff_left (subtreePoly_monic first).ne_zero] at divides
      obtain ⟨rest, secondSplit⟩ := right divides
      exact ⟨rest, (firstSplit.trans (.join (.refl _) secondSplit)).trans
        (ForestIso.join_assoc _ _ _).symm⟩
  · rintro ⟨rest, split⟩
    rw [split.subtreePoly_eq, subtreePoly]
    exact dvd_mul_right _ _

/-- Burghart completeness for all finite forests, including the empty forest. -/
theorem subtreePoly_eq_iff {first second : Forest} :
    subtreePoly first = subtreePoly second ↔ ForestIso first second :=
  ⟨fun equal => iso_of_split (subtreePoly_dvd_iff.mp (dvd_of_eq equal)) equal,
    ForestIso.subtreePoly_eq⟩

/-- The unintegrated generating function is complete even if sampled only
on the open unit square. For each `t = 1 - y`, the variable `s = xy` ranges
over an interval; then each coefficient in `s` agrees on an interval of `t`. -/
theorem cluster_eq_iff {first second : Forest} :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, cluster x y first = cluster x y second) ↔
      ForestIso first second := by
  constructor
  · intro equal
    apply subtreePoly_eq_iff.mp
    ext i : 2
    apply Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).mono
    intro t ht
    have positive := sub_pos.mpr ht.2
    have specialized :
        (subtreePoly first).map (eval₂RingHom (algebraMap ℚ ℝ) t) =
        (subtreePoly second).map (eval₂RingHom (algebraMap ℚ ℝ) t) := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.Ioo_infinite positive).mono
      intro s hs
      have same := equal (s / (1 - t)) ⟨div_pos hs.1 positive, (div_lt_one positive).mpr hs.2⟩
        (1 - t) ⟨positive, sub_lt_self _ ht.1⟩
      rw [← subtreePoly_cluster, ← subtreePoly_cluster, sub_sub_cancel,
        div_mul_cancel₀ _ positive.ne'] at same
      simpa only [Set.mem_ofPred_eq, eval_map] using same
    have sameCoeff := congrArg (fun p : ℝ[X] => p.coeff i) specialized
    simpa only [Set.mem_ofPred_eq, eval_map, coeff_map, coe_eval₂RingHom] using sameCoeff
  · exact fun iso x _ y _ => iso.cluster_eq x y

/-- The substitution `t = (1 - s)ξ` in the manuscript's polynomial `G`.
The outer variable remains `s` and the inner variable now denotes `ξ`. -/
def scaleBoundary : ℚ[X][X] →+* ℚ[X][X] :=
  eval₂RingHom (eval₂RingHom (C.comp C) ((1 - X) * C X)) X

theorem scaleBoundary_X : scaleBoundary X = X := by
  rw [scaleBoundary, coe_eval₂RingHom, eval₂_X]

theorem scaleBoundary_C_X : scaleBoundary (C X) = (1 - X) * C X := by
  rw [scaleBoundary, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, eval₂_X]

private theorem scaleBoundary_constant :
    (constantCoeff : ℚ[X][X] →+* ℚ[X]).comp scaleBoundary = constantCoeff := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, scaleBoundary, coe_eval₂RingHom, eval₂_C,
        constantCoeff_apply, coeff_C_zero]
    · simp only [RingHom.comp_apply, scaleBoundary_C_X, constantCoeff_apply, mul_coeff_zero,
        coeff_sub, AddMonoidAlgebra.coeff_one_zero, coeff_X_zero, coeff_C_zero, sub_zero, one_mul]
  · rw [RingHom.comp_apply, scaleBoundary_X]

/-- The substitution preserves the lowest nonzero coefficient in `s`:
divide out its power of `s`, then set `s = 0`. -/
theorem scaleBoundary_injective : Function.Injective scaleBoundary := by
  rw [injective_iff_map_eq_zero]
  intro poly zero
  ext n : 2
  rw [coeff_zero]
  induction n using Nat.strong_induction_on with
  | ind n earlier =>
    obtain ⟨rest, factor⟩ := X_pow_dvd_iff.mpr earlier
    rw [factor, map_mul, map_pow, scaleBoundary_X] at zero
    have restZero := (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ X_ne_zero)
    have constant := DFunLike.congr_fun scaleBoundary_constant rest
    rw [RingHom.comp_apply, restZero, map_zero, constantCoeff_apply] at constant
    rw [factor]
    simpa only [zero_add] using (coeff_X_pow_mul rest n 0).trans constant.symm

/-- Comparing the `G` polynomials suffices, including for a product of
child trees left after a zero-length initial segment. -/
theorem scaledSubtreePoly_eq_iff {first second : Forest} :
    scaleBoundary (subtreePoly first) = scaleBoundary (subtreePoly second) ↔
      ForestIso first second :=
  scaleBoundary_injective.eq_iff.trans subtreePoly_eq_iff

end Sidep.Bonsai
