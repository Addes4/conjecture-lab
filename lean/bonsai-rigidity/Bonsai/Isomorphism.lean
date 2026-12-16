module

public import Bonsai.Records
public import Bonsai.Segments

/-! The congruence used in polynomial factorization agrees with actual
vertex bijections preserving and reflecting the directed parent edges.
Distinct occurrences of the same child tree remain distinct vertices. -/

@[expose] public section
noncomputable section
namespace Sidep.Bonsai
open Forest
open scoped Classical

variable {F G : Forest}

theorem ForestIso.isomorphic (iso : ForestIso F G) : Isomorphic F G := by
  induction iso with
  | refl forest => exact ⟨RootedIso.refl forest⟩
  | symm _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨e.symm⟩
  | trans _ _ left right =>
    obtain ⟨e⟩ := left
    obtain ⟨g⟩ := right
    exact ⟨e.trans g⟩
  | root _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨e.graft⟩
  | join _ _ left right =>
    obtain ⟨e⟩ := left
    obtain ⟨g⟩ := right
    exact ⟨e.disjointUnion g⟩
  | join_empty forest => exact ⟨RootedIso.joinEmpty forest⟩
  | join_comm first second => exact ⟨RootedIso.joinComm first second⟩
  | join_assoc first second third => exact ⟨RootedIso.joinAssoc first second third⟩

/-- The forest immediately below a vertex. -/
def crown : (F : Forest) → Vertex F → Forest
  | empty, v => nomatch v
  | root children, none => children
  | root children, some v => crown children v
  | join left _, Sum.inl v => crown left v
  | join _ right, Sum.inr v => crown right v

theorem crown_order_lt (F : Forest) (v : Vertex F) : order (crown F v) < order F := by
  induction F with
  | empty => exact nomatch v
  | root children ih =>
    cases v with
    | none => change order children < 1 + order children; omega
    | some w =>
      change order (crown children w) < 1 + order children
      have := ih w
      omega
  | join left right first second =>
    cases v with
    | inl w =>
      change order (crown left w) < order left + order right
      exact (first w).trans_le (Nat.le_add_right _ _)
    | inr w =>
      change order (crown right w) < order left + order right
      exact (second w).trans_le (Nat.le_add_left _ _)

private theorem component_copy {v : Vertex F} (hv : IsRoot F v) :
    ∃ f : Vertex (root (crown F v)) → Vertex F,
      Function.Injective f ∧
      (∀ a b, Ancestor F (f a) (f b) ↔ Ancestor (root (crown F v)) a b) ∧
      (∀ w, Ancestor F v w ↔ ∃ a, f a = w) := by
  induction F with
  | empty => exact nomatch v
  | root children =>
    have nv := (isRoot_root_iff _).mp hv
    subst v
    refine ⟨id, Function.injective_id, fun _ _ => Iff.rfl, fun w => ?_⟩
    exact ⟨fun _ => ⟨w, rfl⟩, fun _ => by cases w <;> exact True.intro⟩
  | join left right first second =>
    cases v with
    | inl u =>
      have hu : IsRoot left u :=
        fun w h => Sum.inl.inj (hv (Sum.inl w) h)
      obtain ⟨f, inj, anc, image⟩ := first hu
      refine ⟨fun a => Sum.inl (f a), fun _ _ h => inj (Sum.inl.inj h), anc, ?_⟩
      rintro (w | w)
      · exact (image w).trans (exists_congr fun a =>
          ⟨fun h => congrArg Sum.inl h, fun h => Sum.inl.inj h⟩)
      · exact ⟨False.elim, by rintro ⟨_, h⟩; cases h⟩
    | inr u =>
      have hu : IsRoot right u :=
        fun w h => Sum.inr.inj (hv (Sum.inr w) h)
      obtain ⟨f, inj, anc, image⟩ := second hu
      refine ⟨fun a => Sum.inr (f a), fun _ _ h => inj (Sum.inr.inj h), anc, ?_⟩
      rintro (w | w)
      · exact ⟨False.elim, by rintro ⟨_, h⟩; cases h⟩
      · exact (image w).trans (exists_congr fun a =>
          ⟨fun h => congrArg Sum.inr h, fun h => Sum.inr.inj h⟩)

/-- An ancestry-preserving bijection restricts to a bijection on each
rooted component, and then to a bijection on its child forest. -/
theorem RootedIso.crown_iso (e : RootedIso F G) {v : Vertex F} (hv : IsRoot F v) :
    Isomorphic (crown F v) (crown G (e.toEquiv v)) := by
  obtain ⟨f, finj, fanc, fmem⟩ := component_copy hv
  obtain ⟨g, ginj, ganc, gmem⟩ := component_copy ((e.root_iff v).mpr hv)
  have exists_map (a : Vertex (root (crown F v))) :
      ∃ b, g b = e.toEquiv (f a) :=
    (gmem _).mp ((e.ancestor_iff _ _).mpr ((fmem _).mpr ⟨a, rfl⟩))
  choose h equation using exists_map
  have bijective : Function.Bijective h := by
    constructor
    · intro a b same
      apply finj
      apply e.toEquiv.injective
      rw [← equation, ← equation, same]
    · intro b
      obtain ⟨w, hw⟩ := e.toEquiv.surjective (g b)
      obtain ⟨a, ha⟩ := (fmem w).mp
        ((e.ancestor_iff _ _).mp ((gmem _).mpr ⟨b, hw.symm⟩))
      exact ⟨a, ginj ((equation a).trans ((congrArg e.toEquiv ha).trans hw))⟩
  apply isomorphic_root_iff.mp
  refine ⟨⟨Equiv.ofBijective h bijective, fun a b => ?_⟩⟩
  exact (ganc (h a) (h b)).symm.trans (by
    rw [equation, equation, e.ancestor_iff]
    exact fanc a b)

private theorem root_inl (F G : Forest) (u : Vertex F) :
    IsRoot (join F G) (Sum.inl u) ↔ IsRoot F u := by
  constructor
  · exact fun h w hw => Sum.inl.inj (h (Sum.inl w) hw)
  · rintro h (w | w) hw
    · exact congrArg Sum.inl (h w hw)
    · exact False.elim hw

private theorem root_inr (F G : Forest) (u : Vertex G) :
    IsRoot (join F G) (Sum.inr u) ↔ IsRoot G u := by
  constructor
  · exact fun h w hw => Sum.inr.inj (h (Sum.inr w) hw)
  · rintro h (w | w) hw
    · exact False.elim hw
    · exact congrArg Sum.inr (h w hw)

private theorem product_over_roots (F : Forest) :
    subtreePoly F = ∏ v : Vertex F,
      if IsRoot F v then subtreePoly (root (crown F v)) else 1 := by
  induction F with
  | empty =>
    let _ : IsEmpty (Vertex empty) := inferInstanceAs (IsEmpty Empty)
    simp [subtreePoly]
  | root children =>
    symm
    calc
      _ = if IsRoot (root children) none then
          subtreePoly (root (crown (root children) none)) else 1 := by
        apply Finset.prod_eq_single_of_mem (none : Vertex (root children)) (Finset.mem_univ _)
        intro v _ different
        exact ite_eq_right (mt (isRoot_root_iff v).mp different)
      _ = _ := by
        rw [ite_eq_left ((isRoot_root_iff (F := children) none).mpr rfl)]
        rfl
  | join left right first second =>
    rw [subtreePoly, first, second]
    change _ = ∏ v : Vertex left ⊕ Vertex right,
      if IsRoot (join left right) v then subtreePoly (root (crown (join left right) v)) else 1
    rw [Fintype.prod_sum_type]
    simp only [root_inl, root_inr, crown]

theorem RootedIso.subtreePoly_eq (e : RootedIso F G) : subtreePoly F = subtreePoly G := by
  suffices general : ∀ n : ℕ, ∀ A B, order A = n → RootedIso A B →
      subtreePoly A = subtreePoly B from general _ _ _ rfl e
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B size equiv
    rw [product_over_roots A, product_over_roots B]
    apply Fintype.prod_equiv equiv.toEquiv
    intro v
    by_cases hv : IsRoot A v
    · obtain ⟨children⟩ := equiv.crown_iso hv
      have smaller := (crown_order_lt A v).trans_eq size
      rw [ite_eq_left hv, ite_eq_left ((equiv.root_iff v).mpr hv), subtreePoly, subtreePoly,
        ih _ smaller _ _ rfl children]
    · rw [ite_eq_right hv, ite_eq_right (mt (equiv.root_iff v).mp hv)]

theorem forestIso_iff_isomorphic : ForestIso F G ↔ Isomorphic F G :=
  ⟨ForestIso.isomorphic, fun ⟨e⟩ => subtreePoly_eq_iff.mp e.subtreePoly_eq⟩

theorem scaledPolynomial_iff_isomorphic :
    scaleBoundary (subtreePoly F) = scaleBoundary (subtreePoly G) ↔ Isomorphic F G :=
  scaledSubtreePoly_eq_iff.trans forestIso_iff_isomorphic

theorem skeleton_representation (children : Forest) :
    ∃ tree : Skeleton, Isomorphic tree.expand (root children) := by
  obtain ⟨tree, iso⟩ := Skeleton.expand_surjective children
  exact ⟨tree, iso.isomorphic⟩

end Sidep.Bonsai
