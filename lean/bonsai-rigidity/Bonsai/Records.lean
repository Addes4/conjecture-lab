module

public import Bonsai.Pairs
public import Bonsai.ComparisonEvent
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Equiv.Option
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite record cuts on rooted forests.

The sample space consists of bijections to the ranks `0, ..., order F - 1`.
The maximum on a vertex's inclusive ancestor path names its component.
We compare these fibers with the equivalence closure of the retained parent
edges and count them by averaging over the finite sample space.
-/

@[expose] public section
noncomputable section
namespace Sidep.Bonsai

open Forest Finset
open scoped Classical

/-- Grafting adds one vertex. A join keeps the occurrences of the two
forests separate, even when they are identical expressions. -/
def Vertex : Forest → Type
  | empty => Empty
  | root F => Option (Vertex F)
  | join F G => Sum (Vertex F) (Vertex G)

instance vertexFintype : (F : Forest) → Fintype (Vertex F)
  | empty => inferInstanceAs (Fintype Empty)
  | root F =>
    letI := vertexFintype F
    inferInstanceAs (Fintype (Option (Vertex F)))
  | join F G =>
    letI := vertexFintype F
    letI := vertexFintype G
    inferInstanceAs (Fintype (Sum (Vertex F) (Vertex G)))

instance vertexDecidableEq : (F : Forest) → DecidableEq (Vertex F)
  | empty => inferInstanceAs (DecidableEq Empty)
  | root F =>
    letI := vertexDecidableEq F
    inferInstanceAs (DecidableEq (Option (Vertex F)))
  | join F G =>
    letI := vertexDecidableEq F
    letI := vertexDecidableEq G
    inferInstanceAs (DecidableEq (Sum (Vertex F) (Vertex G)))

@[simp] theorem card_vertex (F : Forest) : Fintype.card (Vertex F) = order F := by
  induction F with
  | empty =>
    change Fintype.card Empty = 0
    simp
  | root F ih =>
    change Fintype.card (Option (Vertex F)) = 1 + order F
    rw [Fintype.card_option, ih, Nat.add_comm]
  | join F G left right =>
    change Fintype.card (Sum (Vertex F) (Vertex G)) = order F + order G
    rw [Fintype.card_sum, left, right]

/-- Inclusive ancestry, with the ancestor in the first argument. -/
def Ancestor : (F : Forest) → Vertex F → Vertex F → Prop
  | empty, a, _ => nomatch a
  | root _, none, _ => True
  | root _, some _, none => False
  | root F, some a, some b => Ancestor F a b
  | join F _, Sum.inl a, Sum.inl b => Ancestor F a b
  | join _ G, Sum.inr a, Sum.inr b => Ancestor G a b
  | join _ _, _, _ => False

variable {F G H : Forest}

@[simp] theorem ancestor_refl (F : Forest) (v : Vertex F) : Ancestor F v v := by
  induction F with
  | empty => exact nomatch v
  | root F ih => cases v <;> simp [Ancestor, ih]
  | join F G left right => cases v <;> simp [Ancestor, left, right]

theorem ancestor_trans {u v w : Vertex F} (huv : Ancestor F u v) (hvw : Ancestor F v w) :
    Ancestor F u w := by
  induction F with
  | empty => exact nomatch u
  | root F ih =>
    cases u <;> cases v <;> cases w <;> simp_all [Ancestor]
    exact ih huv hvw
  | join F G left right =>
    cases u <;> cases v <;> cases w <;> simp_all [Ancestor]
    · exact left huv hvw
    · exact right huv hvw

theorem ancestor_antisymm {u v : Vertex F} (huv : Ancestor F u v) (hvu : Ancestor F v u) :
    u = v := by
  induction F with
  | empty => exact nomatch u
  | root F ih =>
    cases u <;> cases v
    · rfl
    · exact False.elim hvu
    · exact False.elim huv
    · exact congrArg some (ih huv hvu)
  | join F G left right =>
    cases u <;> cases v
    · exact congrArg Sum.inl (left huv hvu)
    · exact False.elim huv
    · exact False.elim huv
    · exact congrArg Sum.inr (right huv hvu)

/-- The ancestors of one vertex form a chain, even in a forest. -/
theorem ancestor_chain {u v w : Vertex F} (huw : Ancestor F u w) (hvw : Ancestor F v w) :
    Ancestor F u v ∨ Ancestor F v u := by
  induction F with
  | empty => exact nomatch u
  | root F ih =>
    cases u <;> cases v <;> cases w <;> simp_all [Ancestor]
    exact ih huw hvw
  | join F G left right =>
    cases u <;> cases v <;> cases w <;> simp_all [Ancestor]
    · exact left huw hvw
    · exact right huw hvw

def ancestors (F : Forest) (v : Vertex F) : Finset (Vertex F) :=
  univ.filter (fun u => Ancestor F u v)

def descendants (F : Forest) (u : Vertex F) : Finset (Vertex F) :=
  univ.filter (Ancestor F u)

@[simp] theorem mem_ancestors {u v : Vertex F} :
    u ∈ ancestors F v ↔ Ancestor F u v := by simp [ancestors]

@[simp] theorem mem_descendants {u v : Vertex F} :
    v ∈ descendants F u ↔ Ancestor F u v := by simp [descendants]

def level (F : Forest) (v : Vertex F) : ℕ := (ancestors F v).card

theorem level_pos (v : Vertex F) : 0 < level F v :=
  card_pos.mpr ⟨v, mem_ancestors.mpr (ancestor_refl F v)⟩

theorem level_lt {u v : Vertex F} (huv : Ancestor F u v) (hne : u ≠ v) :
    level F u < level F v := by
  apply card_lt_card
  constructor
  · intro w hw
    exact mem_ancestors.mpr (ancestor_trans (mem_ancestors.mp hw) huv)
  · intro h
    have hv := h (mem_ancestors.mpr (ancestor_refl F v))
    exact hne (ancestor_antisymm huv (mem_ancestors.mp hv))

def IsRoot (F : Forest) (v : Vertex F) : Prop :=
  ∀ u, Ancestor F u v → u = v

/-- The directed edges are precisely the covers of the ancestor order. -/
def Parent (F : Forest) (u v : Vertex F) : Prop :=
  Ancestor F u v ∧ u ≠ v ∧
    ∀ w, Ancestor F u w → Ancestor F w v → w = u ∨ w = v

theorem ancestor_of_parent {u v w : Vertex F} (hv : Parent F v w)
    (hu : Ancestor F u w) (hne : u ≠ w) : Ancestor F u v := by
  rcases ancestor_chain hu hv.1 with h | h
  · exact h
  rcases hv.2.2 u h hu with h | h
  · rw [h]
    exact ancestor_refl F _
  · exact (hne h).elim

theorem parent_unique {u v w : Vertex F} (hu : Parent F u w) (hv : Parent F v w) :
    u = v :=
  ancestor_antisymm (ancestor_of_parent hv hu.1 hu.2.1) (ancestor_of_parent hu hv.1 hv.2.1)

theorem exists_parent {v : Vertex F} (h : ¬IsRoot F v) : ∃ u, Parent F u v := by
  let proper := (ancestors F v).erase v
  have hn : proper.Nonempty := by
    unfold IsRoot at h
    push Not at h
    obtain ⟨u, hu, hne⟩ := h
    exact ⟨u, mem_erase.mpr ⟨hne, mem_ancestors.mpr hu⟩⟩
  obtain ⟨u, hu, maxLevel⟩ := proper.exists_max_image (level F) hn
  obtain ⟨hne, huv⟩ := mem_erase.mp hu
  refine ⟨u, mem_ancestors.mp huv, hne, ?_⟩
  intro w huw hwv
  by_cases he : w = v
  · exact Or.inr he
  refine Or.inl (by_contra fun hwu => ?_)
  exact (not_lt_of_ge (maxLevel w (mem_erase.mpr ⟨he, mem_ancestors.mpr hwv⟩)))
    (level_lt huw (Ne.symm hwu))

theorem ancestor_iff_parent_path {u v : Vertex F} :
    Ancestor F u v ↔ Relation.ReflTransGen (Parent F) u v := by
  constructor
  · intro huv
    induction h : level F v using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      by_cases he : u = v
      · subst v
        exact .refl
      obtain ⟨w, hw⟩ := exists_parent (fun hr => he (hr u huv))
      have hlt : level F w < n := h ▸ level_lt hw.1 hw.2.1
      exact .tail (ih _ hlt (v := w) (ancestor_of_parent hw huv he) rfl) hw
  · intro h
    induction h with
    | refl => exact ancestor_refl _ _
    | tail _ edge ih => exact ancestor_trans ih edge.1

/-! ### Path maxima and cuts -/

/-- A labelling is a bijection, so ties cannot occur. -/
abbrev Labelling (F : Forest) := Vertex F ≃ Fin (order F)

instance labellingNonempty (F : Forest) : Nonempty (Labelling F) :=
  ⟨Fintype.equivFinOfCardEq (card_vertex F)⟩

@[simp] theorem card_labelling (F : Forest) :
    Fintype.card (Labelling F) = (order F).factorial := by
  let e : Labelling F := Fintype.equivFinOfCardEq (card_vertex F)
  rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl (Fin (order F))))]
  exact Fintype.card_perm.trans (congrArg Nat.factorial (Fintype.card_fin _))

def IsRecord (σ : Labelling F) (v : Vertex F) : Prop :=
  ∀ u, Ancestor F u v → u ≠ v → σ u < σ v

def records (σ : Labelling F) : Finset (Vertex F) := univ.filter (IsRecord σ)

@[simp] theorem mem_records {σ : Labelling F} {v : Vertex F} :
    v ∈ records σ ↔ IsRecord σ v := by simp [records]

theorem root_isRecord (σ : Labelling F) {v : Vertex F} (hv : IsRoot F v) :
    IsRecord σ v :=
  fun u hu ne => (ne (hv u hu)).elim

/-- `IsPeak σ v w` means that `v` attains the maximum on the path to `w`. -/
def IsPeak (σ : Labelling F) (v w : Vertex F) : Prop :=
  Ancestor F v w ∧ ∀ u, Ancestor F u w → σ u ≤ σ v

theorem peak_exists (σ : Labelling F) (w : Vertex F) : ∃ v, IsPeak σ v w := by
  obtain ⟨v, hv, largest⟩ := (ancestors F w).exists_max_image σ
    ⟨w, mem_ancestors.mpr (ancestor_refl F w)⟩
  exact ⟨v, mem_ancestors.mp hv, fun u hu => largest u (mem_ancestors.mpr hu)⟩

theorem peak_unique {σ : Labelling F} {u v w : Vertex F}
    (hu : IsPeak σ u w) (hv : IsPeak σ v w) : u = v :=
  σ.injective (le_antisymm (hv.2 _ hu.1) (hu.2 _ hv.1))

def leader (σ : Labelling F) (w : Vertex F) : Vertex F := (peak_exists σ w).choose

theorem leader_spec (σ : Labelling F) (w : Vertex F) : IsPeak σ (leader σ w) w :=
  (peak_exists σ w).choose_spec

theorem leader_eq_iff {σ : Labelling F} {v w : Vertex F} :
    leader σ w = v ↔ IsPeak σ v w :=
  ⟨fun h => h ▸ leader_spec σ w, peak_unique (leader_spec σ w)⟩

theorem IsPeak.isRecord {σ : Labelling F} {v w : Vertex F} (hv : IsPeak σ v w) :
    IsRecord σ v := by
  intro u hu ne
  exact lt_of_le_of_ne (hv.2 u (ancestor_trans hu hv.1)) (σ.injective.ne ne)

theorem leader_isRecord (σ : Labelling F) (w : Vertex F) : IsRecord σ (leader σ w) :=
  (leader_spec σ w).isRecord

@[simp] theorem leader_self_iff {σ : Labelling F} {v : Vertex F} :
    leader σ v = v ↔ IsRecord σ v := by
  rw [leader_eq_iff]
  refine ⟨IsPeak.isRecord, fun h => ⟨ancestor_refl _ _, ?_⟩⟩
  intro u hu
  by_cases he : u = v
  · exact le_of_eq (congrArg σ he)
  · exact (h u hu he).le

/-- Empty at a nonrecord. At a record this is its entire cut component. -/
def component (σ : Labelling F) (v : Vertex F) : Finset (Vertex F) :=
  univ.filter (IsPeak σ v)

@[simp] theorem mem_component {σ : Labelling F} {v w : Vertex F} :
    w ∈ component σ v ↔ IsPeak σ v w := by simp [component]

theorem component_eq_fiber (σ : Labelling F) (v : Vertex F) :
    component σ v = univ.filter (fun w => leader σ w = v) := by
  ext w
  simp [leader_eq_iff]

@[simp] theorem self_mem_component {σ : Labelling F} {v : Vertex F} :
    v ∈ component σ v ↔ IsRecord σ v := by
  rw [mem_component, ← leader_eq_iff, leader_self_iff]

theorem component_nonempty_iff {σ : Labelling F} {v : Vertex F} :
    (component σ v).Nonempty ↔ IsRecord σ v :=
  ⟨fun ⟨_, hw⟩ => (mem_component.mp hw).isRecord,
    fun hv => ⟨v, self_mem_component.mpr hv⟩⟩

theorem component_pos_iff {σ : Labelling F} {v : Vertex F} :
    0 < (component σ v).card ↔ IsRecord σ v :=
  card_pos.trans component_nonempty_iff

theorem component_subset_descendants (σ : Labelling F) (v : Vertex F) :
    component σ v ⊆ descendants F v :=
  fun _ hw => mem_descendants.mpr (mem_component.mp hw).1

theorem component_size_le (σ : Labelling F) (v : Vertex F) :
    (component σ v).card ≤ order F := by
  simpa using (card_le_univ (component σ v))

theorem component_disjoint (σ : Labelling F) {u v : Vertex F} (hne : u ≠ v) :
    Disjoint (component σ u) (component σ v) := by
  rw [Finset.disjoint_left]
  exact fun _ hu hv => hne (peak_unique (mem_component.mp hu) (mem_component.mp hv))

theorem component_cover (σ : Labelling F) (w : Vertex F) :
    ∃! v, v ∈ records σ ∧ w ∈ component σ v := by
  refine ⟨leader σ w, ⟨mem_records.mpr (leader_isRecord σ w),
    mem_component.mpr (leader_spec σ w)⟩, ?_⟩
  exact fun _ h => peak_unique (mem_component.mp h.2) (leader_spec σ w)

/-- An edge is retained precisely when its lower endpoint is not a record. -/
def Kept (σ : Labelling F) (u v : Vertex F) : Prop :=
  Parent F u v ∧ ¬IsRecord σ v

/-- Equivalence closure makes the retained directed edges undirected paths. -/
def CutConnected (σ : Labelling F) : Vertex F → Vertex F → Prop :=
  Relation.EqvGen (Kept σ)

theorem leader_eq_of_kept {σ : Labelling F} {u v : Vertex F} (h : Kept σ u v) :
    leader σ u = leader σ v := by
  have ne : leader σ v ≠ v := fun he => h.2 (leader_self_iff.mp he)
  have peak := leader_spec σ v
  exact leader_eq_iff.mpr ⟨ancestor_of_parent h.1 peak.1 ne,
    fun w hw => peak.2 w (ancestor_trans hw h.1.1)⟩

theorem kept_iff_same_leader (σ : Labelling F) {u v : Vertex F} (h : Parent F u v) :
    Kept σ u v ↔ leader σ u = leader σ v := by
  refine ⟨leader_eq_of_kept, fun he => ⟨h, ?_⟩⟩
  intro hv
  have he' : leader σ u = v := he.trans (leader_self_iff.mpr hv)
  exact h.2.1 (ancestor_antisymm h.1 (leader_eq_iff.mp he').1)

theorem kept_path_to_vertex (σ : Labelling F) (v : Vertex F) :
    Relation.ReflTransGen (Kept σ) (leader σ v) v := by
  induction h : level F v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hv : IsRecord σ v
    · rw [leader_self_iff.mpr hv]
    obtain ⟨u, hu⟩ := exists_parent (fun hr => hv (root_isRecord σ hr))
    have kept : Kept σ u v := ⟨hu, hv⟩
    have hlt : level F u < n := h ▸ level_lt hu.1 hu.2.1
    rw [← leader_eq_of_kept kept]
    exact .tail (ih _ hlt (v := u) rfl) kept

theorem connected_to_leader (σ : Labelling F) (v : Vertex F) :
    CutConnected σ (leader σ v) v := by
  have path := kept_path_to_vertex σ v
  generalize leader σ v = u at path ⊢
  induction path with
  | refl => exact .refl _
  | tail _ h ih => exact .trans _ _ _ ih (.rel _ _ h)

theorem cutConnected_iff {σ : Labelling F} {u v : Vertex F} :
    CutConnected σ u v ↔ leader σ u = leader σ v := by
  constructor
  · intro h
    induction h with
    | rel _ _ edge => exact leader_eq_of_kept edge
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  · intro h
    have left := connected_to_leader σ u
    rw [h] at left
    exact .trans _ _ _ (.symm _ _ left) (connected_to_leader σ v)

/-- The fiber description is equivalent to taking the cut component
of a record, and every such component contains exactly one record. -/
theorem mem_component_iff_cutConnected {σ : Labelling F} {v w : Vertex F} :
    w ∈ component σ v ↔ IsRecord σ v ∧ CutConnected σ v w := by
  rw [mem_component, ← leader_eq_iff, cutConnected_iff]
  constructor
  · intro h
    have hv : IsRecord σ v := (leader_eq_iff.mp h).isRecord
    exact ⟨hv, (leader_self_iff.mpr hv).trans h.symm⟩
  · exact fun h => h.2.symm.trans (leader_self_iff.mpr h.1)

theorem unique_record_of_cut (σ : Labelling F) (w : Vertex F) :
    ∃! v, IsRecord σ v ∧ CutConnected σ v w := by
  simpa only [mem_records, mem_component_iff_cutConnected, and_self_left] using component_cover σ w

/-! ### Record partition and uniform expectation -/

/-- One block of the partition of the *labels*. -/
def labelBlock (σ : Labelling F) (v : Vertex F) : Finset (Fin (order F)) :=
  (component σ v).map σ.toEmbedding

def recordPartition (σ : Labelling F) : Finset (Finset (Fin (order F))) :=
  (records σ).image (labelBlock σ)

@[simp] theorem card_labelBlock (σ : Labelling F) (v : Vertex F) :
    (labelBlock σ v).card = (component σ v).card :=
  card_map _

@[simp] theorem mem_labelBlock {σ : Labelling F} {v w : Vertex F} :
    σ w ∈ labelBlock σ v ↔ w ∈ component σ v := by
  simp [labelBlock]

theorem block_nonempty {σ : Labelling F} {block : Finset (Fin (order F))}
    (h : block ∈ recordPartition σ) : block.Nonempty := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp h
  exact ⟨σ v, mem_labelBlock.mpr (self_mem_component.mpr (mem_records.mp hv))⟩

theorem unique_label_block (σ : Labelling F) (label : Fin (order F)) :
    ∃! block, block ∈ recordPartition σ ∧ label ∈ block := by
  obtain ⟨w, rfl⟩ := σ.surjective label
  obtain ⟨v, ⟨hv, hw⟩, unique⟩ := component_cover σ w
  refine ⟨labelBlock σ v, ⟨mem_image_of_mem _ hv, mem_labelBlock.mpr hw⟩, ?_⟩
  rintro block ⟨hb, hm⟩
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
  exact congrArg (labelBlock σ) (unique u ⟨hu, mem_labelBlock.mp hm⟩)

theorem labelBlock_injOn (σ : Labelling F) :
    Set.InjOn (labelBlock σ) (records σ) := by
  intro u hu v _ he
  have hm : σ u ∈ labelBlock σ v := he ▸
    mem_labelBlock.mpr (self_mem_component.mpr (mem_records.mp hu))
  exact peak_unique (mem_component.mp (self_mem_component.mpr (mem_records.mp hu)))
    (mem_component.mp (mem_labelBlock.mp hm))

/-- Count only components rooted at records. This convention gives zero
at order zero, including in the empty forest. -/
def bonsaiCount (σ : Labelling F) (k : ℕ) : ℕ :=
  ((records σ).filter fun v => (component σ v).card = k).card

theorem bonsaiCount_eq_partition (σ : Labelling F) (k : ℕ) :
    bonsaiCount σ k = ((recordPartition σ).filter fun block => block.card = k).card := by
  rw [recordPartition, filter_image]
  simp only [card_labelBlock]
  exact (card_image_iff.mpr ((labelBlock_injOn σ).mono (filter_subset _ _))).symm

@[simp] theorem bonsaiCount_zero (σ : Labelling F) : bonsaiCount σ 0 = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hr, hzero⟩ := mem_filter.mp hv
  exact (component_pos_iff.mpr (mem_records.mp hr)).ne' hzero

theorem bonsaiCount_of_order_lt (σ : Labelling F) {k : ℕ} (hk : order F < k) :
    bonsaiCount σ k = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  exact (component_size_le σ v).not_gt ((mem_filter.mp hv).2.symm ▸ hk)

theorem sum_component_sizes (σ : Labelling F) :
    ∑ v ∈ records σ, (component σ v).card = order F := by
  simp_rw [component_eq_fiber]
  rw [sum_card_fiberwise_eq_card_filter]
  simp [leader_isRecord]

theorem sum_bonsaiCount_mul (σ : Labelling F) {n : ℕ} (hn : order F ≤ n) (f : ℕ → ℝ) :
    ∑ k ∈ range (n+1), (bonsaiCount σ k : ℝ) * f k =
      ∑ v ∈ records σ, f (component σ v).card := by
  unfold bonsaiCount
  simp_rw [← Finset.sum_boole, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  have hmem := mem_range.mpr (Nat.lt_succ_of_le ((component_size_le σ v).trans hn))
  simp only [sum_ite_eq, hmem, ↓reduceIte]

theorem sum_bonsaiCount_sizes (σ : Labelling F) :
    ∑ k ∈ range (order F+1), bonsaiCount σ k * k = order F := by
  have he := sum_bonsaiCount_mul σ (le_refl (order F)) (fun k => (k : ℝ))
  rw [← Nat.cast_sum, sum_component_sizes] at he
  exact_mod_cast he

/-- The uniform average over the actual bijections; no integral is
involved in the definition. -/
def uniformMean (F : Forest) (f : Labelling F → ℝ) : ℝ :=
  (∑ σ, f σ) / (Fintype.card (Labelling F) : ℝ)

def eventProbability (F : Forest) (event : Labelling F → Prop) : ℝ :=
  uniformMean F fun σ => if event σ then 1 else 0

def componentProbability (F : Forest) (v : Vertex F) (k : ℕ) : ℝ :=
  eventProbability F fun σ => IsRecord σ v ∧ (component σ v).card = k

/-- The manuscript's marginal `eₖ`. -/
def expectedCount (F : Forest) (k : ℕ) : ℝ :=
  uniformMean F fun σ => (bonsaiCount σ k : ℝ)

/-- The probability generating sum with expected numbers as coefficients. -/
def recordExpectation (F : Forest) (x : ℝ) : ℝ :=
  ∑ k ∈ range (order F + 1), expectedCount F k * x ^ k

theorem uniformMean_const (F : Forest) (c : ℝ) :
    uniformMean F (fun _ => c) = c := by
  have hn : (Fintype.card (Labelling F) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  rw [uniformMean, sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hn]

theorem uniformMean_sum {α : Type} (F : Forest) (s : Finset α)
    (f : Labelling F → α → ℝ) :
    uniformMean F (fun σ => ∑ a ∈ s, f σ a) = ∑ a ∈ s, uniformMean F (fun σ => f σ a) := by
  unfold uniformMean
  rw [sum_comm, Finset.sum_div]

theorem eventProbability_eq_count (F : Forest) (event : Labelling F → Prop) :
    eventProbability F event =
      ((univ.filter event).card : ℝ) / ((order F).factorial : ℝ) := by
  simp [eventProbability, uniformMean, sum_boole]

theorem expectedCount_eq_partition_mean (F : Forest) (k : ℕ) :
    expectedCount F k = uniformMean F fun σ =>
      (((recordPartition σ).filter (fun block => block.card = k)).card : ℝ) := by
  simp only [expectedCount, bonsaiCount_eq_partition]

theorem expectedCount_eq_sum (F : Forest) (k : ℕ) :
    expectedCount F k = ∑ v, componentProbability F v k := by
  unfold expectedCount componentProbability eventProbability
  rw [← uniformMean_sum]
  congr 1
  funext σ
  simp only [bonsaiCount, ← Finset.sum_boole, records, sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases hr : IsRecord σ v <;> simp [hr]

theorem expectedCount_nonneg (F : Forest) (k : ℕ) : 0 ≤ expectedCount F k := by
  unfold expectedCount uniformMean
  positivity

@[simp] theorem expectedCount_zero (F : Forest) : expectedCount F 0 = 0 := by
  simp [expectedCount, uniformMean]

theorem expectedCount_of_order_lt {k : ℕ} (hk : order F < k) : expectedCount F k = 0 := by
  simp [expectedCount, uniformMean, fun σ => bonsaiCount_of_order_lt σ hk]

theorem sum_expectedCount_mul (F : Forest) {n : ℕ} (hn : order F ≤ n) (f : ℕ → ℝ) :
    ∑ k ∈ range (n+1), expectedCount F k * f k =
      uniformMean F (fun σ => ∑ v ∈ records σ, f (component σ v).card) := by
  unfold expectedCount uniformMean
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, sum_comm]
  simp_rw [sum_bonsaiCount_mul _ hn]

theorem recordExpectation_eq_mean (F : Forest) (x : ℝ) :
    recordExpectation F x = uniformMean F fun σ =>
      ∑ v ∈ records σ, x ^ (component σ v).card :=
  sum_expectedCount_mul F le_rfl (fun k => x ^ k)

theorem sum_expectedCount_sizes (F : Forest) {n : ℕ} (hn : order F ≤ n) :
    ∑ k ∈ range (n+1), expectedCount F k * (k : ℝ) = (order F : ℝ) := by
  rw [sum_expectedCount_mul F hn]
  simp_rw [← Nat.cast_sum, sum_component_sizes, uniformMean_const]

theorem order_eq_of_expectedCount_eq (he : expectedCount F = expectedCount G) :
    order F = order G := by
  have hf := sum_expectedCount_sizes F (le_max_left (order F) (order G))
  rw [he, sum_expectedCount_sizes G (le_max_right _ _)] at hf
  exact_mod_cast hf.symm

/-! ### From expressions to unordered rooted forests -/

@[simp] theorem isRoot_root_iff (v : Vertex (root F)) :
    IsRoot (root F) v ↔ v = none := by
  constructor
  · intro hv
    exact (hv none (by cases v <;> simp [Ancestor])).symm
  · rintro rfl u hu
    cases u with
    | none => rfl
    | some => exact False.elim hu

@[simp] theorem parent_new_root_iff (v : Vertex F) :
    Parent (root F) none (some v) ↔ IsRoot F v := by
  constructor
  · intro h u hu
    rcases h.2.2 (some u) (by simp [Ancestor]) hu with he | he
    · exact (Option.some_ne_none _ he).elim
    · exact Option.some.inj he
  · intro hv
    refine ⟨by simp [Ancestor], (Option.some_ne_none v).symm, ?_⟩
    intro w _ hw
    cases w with
    | none => exact Or.inl rfl
    | some u => exact Or.inr (congrArg some (hv u hw))

@[simp] theorem parent_under_root_iff (u v : Vertex F) :
    Parent (root F) (some u) (some v) ↔ Parent F u v := by
  constructor
  · intro h
    exact ⟨h.1, fun he => h.2.1 (congrArg some he),
      fun w hw hw' => (h.2.2 (some w) hw hw').imp Option.some.inj Option.some.inj⟩
  · intro h
    refine ⟨h.1, fun he => h.2.1 (Option.some.inj he), ?_⟩
    intro w hw hw'
    cases w with
    | none => exact False.elim hw
    | some w => exact (h.2.2 w hw hw').imp (congrArg some) (congrArg some)

/-- A bijection of vertices preserving and reflecting rooted ancestry.
Equivalently it is an isomorphism of the directed parent graphs. -/
structure RootedIso (F G : Forest) where
  toEquiv : Vertex F ≃ Vertex G
  ancestor_iff (u v : Vertex F) :
    Ancestor G (toEquiv u) (toEquiv v) ↔ Ancestor F u v

def Isomorphic (F G : Forest) : Prop := Nonempty (RootedIso F G)

namespace RootedIso

def refl (F : Forest) : RootedIso F F := ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

def symm (e : RootedIso F G) : RootedIso G F where
  toEquiv := e.toEquiv.symm
  ancestor_iff u v := by
    simpa using (e.ancestor_iff (e.toEquiv.symm u) (e.toEquiv.symm v)).symm

def trans (e : RootedIso F G) (g : RootedIso G H) : RootedIso F H where
  toEquiv := e.toEquiv.trans g.toEquiv
  ancestor_iff u v := (g.ancestor_iff _ _).trans (e.ancestor_iff u v)

theorem order_eq (e : RootedIso F G) : order F = order G := by
  simpa using Fintype.card_congr e.toEquiv

theorem level_eq (e : RootedIso F G) (v : Vertex F) : level F v = level G (e.toEquiv v) := by
  apply Finset.card_equiv e.toEquiv
  intro u
  simp only [mem_ancestors, e.ancestor_iff]

theorem root_iff (e : RootedIso F G) (v : Vertex F) :
    IsRoot G (e.toEquiv v) ↔ IsRoot F v := by
  constructor
  · exact fun hv u hu => e.toEquiv.injective (hv _ ((e.ancestor_iff u v).mpr hu))
  · intro hv u
    obtain ⟨w, rfl⟩ := e.toEquiv.surjective u
    exact fun hw => congrArg e.toEquiv (hv w ((e.ancestor_iff w v).mp hw))

theorem parent_iff (e : RootedIso F G) (u v : Vertex F) :
    Parent G (e.toEquiv u) (e.toEquiv v) ↔ Parent F u v := by
  constructor
  · rintro ⟨ha, hne, hcover⟩
    refine ⟨(e.ancestor_iff u v).mp ha, fun he => hne (congrArg e.toEquiv he), ?_⟩
    intro w hu hv
    exact (hcover (e.toEquiv w) ((e.ancestor_iff _ _).mpr hu)
      ((e.ancestor_iff _ _).mpr hv)).imp
        (fun he => e.toEquiv.injective he) (fun he => e.toEquiv.injective he)
  · rintro ⟨ha, hne, hcover⟩
    refine ⟨(e.ancestor_iff u v).mpr ha, e.toEquiv.injective.ne hne, ?_⟩
    intro w
    obtain ⟨a, rfl⟩ := e.toEquiv.surjective w
    intro hu hv
    exact (hcover a ((e.ancestor_iff _ _).mp hu) ((e.ancestor_iff _ _).mp hv)).imp
      (congrArg e.toEquiv) (congrArg e.toEquiv)

theorem map_ancestor_of_map_parent (f : Vertex F → Vertex G)
    (h : ∀ u v, Parent F u v → Parent G (f u) (f v))
    {u v : Vertex F} (hanc : Ancestor F u v) : Ancestor G (f u) (f v) := by
  rw [ancestor_iff_parent_path] at hanc ⊢
  induction hanc with
  | refl => exact .refl
  | tail _ hp ih => exact .tail ih (h _ _ hp)

def ofParentEquiv (e : Vertex F ≃ Vertex G)
    (edges : ∀ u v, Parent G (e u) (e v) ↔ Parent F u v) : RootedIso F G where
  toEquiv := e
  ancestor_iff u v := by
    constructor
    · intro h
      have back : ∀ a b, Parent G a b → Parent F (e.symm a) (e.symm b) := by
        intro a b hp
        exact (edges _ _).mp (by simpa using hp)
      simpa using map_ancestor_of_map_parent e.symm back h
    · exact map_ancestor_of_map_parent e (fun a b => (edges a b).mpr)

def graft (e : RootedIso F G) : RootedIso (root F) (root G) where
  toEquiv := e.toEquiv.optionCongr
  ancestor_iff u v := by
    rcases u with _ | u <;> rcases v with _ | v
    · rfl
    · rfl
    · rfl
    · exact e.ancestor_iff u v

theorem map_none (e : RootedIso (root F) (root G)) : e.toEquiv none = none :=
  (isRoot_root_iff _).mp ((e.root_iff _).mpr ((isRoot_root_iff _).mpr rfl))

/-- Removing the unique root from an actual vertex isomorphism. -/
def ungraft (e : RootedIso (root F) (root G)) : RootedIso F G := by
  let a : Option (Vertex F) ≃ Option (Vertex G) := e.toEquiv
  have maps (u : Vertex F) : some (a.removeNone u) = a (some u) := by
    apply Equiv.removeNone_some
    have hn : a (some u) ≠ none :=
      fun h => Option.some_ne_none _ (a.injective (h.trans e.map_none.symm))
    exact Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp hn)
  refine ⟨a.removeNone, fun u v => ?_⟩
  change Ancestor (root G) (some (a.removeNone u)) (some (a.removeNone v)) ↔ _
  rw [maps, maps]
  exact e.ancestor_iff (some u) (some v)

def disjointUnion {F' G' : Forest} (e : RootedIso F F') (g : RootedIso G G') :
    RootedIso (join F G) (join F' G') where
  toEquiv := e.toEquiv.sumCongr g.toEquiv
  ancestor_iff u v := by
    rcases u with u | u <;> rcases v with v | v
    · exact e.ancestor_iff u v
    · rfl
    · rfl
    · exact g.ancestor_iff u v

def joinComm (F G : Forest) : RootedIso (join F G) (join G F) where
  toEquiv := Equiv.sumComm _ _
  ancestor_iff u v := by cases u <;> cases v <;> rfl

def joinAssoc (F G H : Forest) : RootedIso (join (join F G) H) (join F (join G H)) where
  toEquiv := Equiv.sumAssoc _ _ _
  ancestor_iff u v := by
    rcases u with (a | b) | c <;> rcases v with (d | e) | f <;> rfl

def joinEmpty (F : Forest) : RootedIso (join F empty) F where
  toEquiv := Equiv.sumEmpty (Vertex F) Empty
  ancestor_iff u v := by
    rcases u with u | u
    · rcases v with v | v
      · rfl
      · exact nomatch v
    · exact nomatch u

/-- Transporting the sample space is a bijection, not just a map
preserving a particular choice of ranks. -/
def relabel (e : RootedIso F G) : Labelling F ≃ Labelling G :=
  Equiv.equivCongr e.toEquiv (finCongr e.order_eq)

theorem relabel_apply (e : RootedIso F G) (σ : Labelling F) (v : Vertex F) :
    e.relabel σ (e.toEquiv v) = Fin.cast e.order_eq (σ v) := by
  change Fin.cast e.order_eq (σ (e.toEquiv.symm (e.toEquiv v))) = _
  rw [e.toEquiv.symm_apply_apply]

theorem peak_iff (e : RootedIso F G) (σ : Labelling F) (v w : Vertex F) :
    IsPeak (e.relabel σ) (e.toEquiv v) (e.toEquiv w) ↔ IsPeak σ v w := by
  unfold IsPeak
  rw [e.ancestor_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h u hu
    have hle := h (e.toEquiv u) ((e.ancestor_iff _ _).mpr hu)
    simpa only [relabel_apply, Fin.cast_le_cast] using hle
  · intro h u
    obtain ⟨a, rfl⟩ := e.toEquiv.surjective u
    rw [e.ancestor_iff, relabel_apply, relabel_apply, Fin.cast_le_cast]
    exact h a

theorem component_card_eq (e : RootedIso F G) (σ : Labelling F) (v : Vertex F) :
    (component σ v).card = (component (e.relabel σ) (e.toEquiv v)).card := by
  apply Finset.card_equiv e.toEquiv
  intro w
  simp only [mem_component, e.peak_iff]

theorem record_iff (e : RootedIso F G) (σ : Labelling F) (v : Vertex F) :
    IsRecord (e.relabel σ) (e.toEquiv v) ↔ IsRecord σ v := by
  rw [← component_pos_iff, ← component_pos_iff, e.component_card_eq]

theorem bonsaiCount_eq (e : RootedIso F G) (σ : Labelling F) (k : ℕ) :
    bonsaiCount σ k = bonsaiCount (e.relabel σ) k := by
  apply Finset.card_equiv e.toEquiv
  intro v
  simp only [mem_filter, mem_records, e.record_iff, e.component_card_eq]

theorem expectedCount_eq (e : RootedIso F G) : expectedCount F = expectedCount G := by
  funext k
  unfold expectedCount uniformMean
  rw [Fintype.card_congr e.relabel]
  congr 1
  exact Fintype.sum_equiv e.relabel _ _ (fun σ => congrArg Nat.cast (e.bonsaiCount_eq σ k))

theorem recordExpectation_eq (e : RootedIso F G) : recordExpectation F = recordExpectation G := by
  funext x
  simp only [recordExpectation, e.order_eq, e.expectedCount_eq]

end RootedIso

theorem isomorphic_iff_parent_equiv :
    Isomorphic F G ↔ ∃ e : Vertex F ≃ Vertex G,
      ∀ u v, Parent G (e u) (e v) ↔ Parent F u v :=
  ⟨fun ⟨e⟩ => ⟨e.toEquiv, e.parent_iff⟩, fun ⟨e, h⟩ => ⟨RootedIso.ofParentEquiv e h⟩⟩

@[simp] theorem isomorphic_root_iff : Isomorphic (root F) (root G) ↔ Isomorphic F G :=
  ⟨fun ⟨e⟩ => ⟨e.ungraft⟩, fun ⟨e⟩ => ⟨e.graft⟩⟩

theorem Isomorphic.expectedCount_eq (h : Isomorphic F G) : expectedCount F = expectedCount G :=
  h.elim RootedIso.expectedCount_eq

/-! ### Symmetry of a uniform labelling -/

def LargestOn (σ : Labelling F) (s : Finset (Vertex F)) (v : Vertex F) : Prop :=
  ∀ w ∈ s, σ w ≤ σ v

theorem eventProbability_congr (A B : Labelling F → Prop)
    (e : Labelling F ≃ Labelling F) (h : ∀ σ, A σ ↔ B (e σ)) :
    eventProbability F A = eventProbability F B := by
  rw [eventProbability_eq_count, eventProbability_eq_count]
  have hc : (univ.filter A).card = (univ.filter B).card := by
    apply Finset.card_equiv e
    intro σ
    simp only [mem_filter, mem_univ, true_and, h]
  rw [hc]

private theorem swap_mem {s : Finset (Vertex F)} {u v w : Vertex F}
    (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) : Equiv.swap u v w ∈ s := by
  rw [Equiv.swap_apply_def]
  split
  · exact hv
  · split <;> assumption

theorem largestOn_probability_eq {s : Finset (Vertex F)} {u v : Vertex F}
    (hu : u ∈ s) (hv : v ∈ s) :
    eventProbability F (fun σ => LargestOn σ s u) =
      eventProbability F (fun σ => LargestOn σ s v) := by
  apply eventProbability_congr _ _ (Equiv.equivCongr (Equiv.swap u v) (Equiv.refl _))
  intro σ
  change LargestOn σ s u ↔ ∀ w ∈ s, σ (Equiv.swap u v w) ≤ σ (Equiv.swap u v v)
  rw [Equiv.swap_apply_right]
  constructor
  · exact fun h w hw => h _ (swap_mem hu hv hw)
  · intro h w hw
    simpa using h _ (swap_mem hu hv hw)

theorem largestOn_probability {s : Finset (Vertex F)} {v : Vertex F} (hv : v ∈ s) :
    eventProbability F (fun σ => LargestOn σ s v) = 1 / (s.card : ℝ) := by
  have perLabel (σ : Labelling F) :
      (∑ u ∈ s, if LargestOn σ s u then (1 : ℝ) else 0) = 1 := by
    obtain ⟨a, ha, largest⟩ := s.exists_max_image σ ⟨v, hv⟩
    have hmax : LargestOn σ s a := largest
    rw [sum_eq_single_of_mem a ha]
    · simp [hmax]
    · intro b hb ne
      have hn : ¬LargestOn σ s b :=
        fun h => ne (σ.injective (le_antisymm (hmax b hb) (h a ha)))
      simp [hn]
  have total : (∑ u ∈ s, eventProbability F (fun σ => LargestOn σ s u)) = 1 := by
    unfold eventProbability
    rw [← uniformMean_sum]
    simp_rw [perLabel, uniformMean_const]
  have same := Finset.sum_congr (s₁ := s) (s₂ := s) rfl
    (fun u hu => largestOn_probability_eq hu hv)
  rw [same, sum_const, nsmul_eq_mul] at total
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨v, hv⟩).ne'
  exact (eq_div_iff hn).mpr ((mul_comm _ _).trans total)

theorem isRecord_iff_largestOn (σ : Labelling F) (v : Vertex F) :
    IsRecord σ v ↔ LargestOn σ (ancestors F v) v := by
  rw [← leader_self_iff, leader_eq_iff]
  simp [IsPeak, LargestOn]

theorem record_probability (v : Vertex F) :
    eventProbability F (fun σ => IsRecord σ v) = 1 / (level F v : ℝ) := by
  simp_rw [isRecord_iff_largestOn]
  exact largestOn_probability (mem_ancestors.mpr (ancestor_refl F v))

theorem component_eq_descendants_iff (σ : Labelling F) (v : Vertex F) :
    component σ v = descendants F v ↔
      LargestOn σ (ancestors F v ∪ descendants F v) v := by
  constructor
  · intro he w hw
    rcases mem_union.mp hw with ha | hd
    · have hv : v ∈ component σ v := by rw [he]; simp
      exact (mem_component.mp hv).2 w (mem_ancestors.mp ha)
    · have hw' : w ∈ component σ v := he.symm ▸ hd
      exact (mem_component.mp hw').2 w (ancestor_refl _ _)
  · intro h
    apply Finset.Subset.antisymm (component_subset_descendants σ v)
    intro w hw
    have hvw := mem_descendants.mp hw
    refine mem_component.mpr ⟨hvw, fun u hu => h u ?_⟩
    exact mem_union.mpr ((ancestor_chain hu hvw).imp mem_ancestors.mpr mem_descendants.mpr)

/-- The probability of keeping the entire fringe: the vertex must be
largest on the union of the fringe and the path above it. -/
theorem full_component_probability (v : Vertex F) :
    componentProbability F v (descendants F v).card =
      1 / ((ancestors F v ∪ descendants F v).card : ℝ) := by
  have he (σ : Labelling F) :
      (IsRecord σ v ∧ (component σ v).card = (descendants F v).card) ↔
        LargestOn σ (ancestors F v ∪ descendants F v) v := by
    rw [← component_eq_descendants_iff]
    constructor
    · intro h
      exact eq_of_subset_of_card_le (component_subset_descendants σ v) h.2.ge
    · intro h
      refine ⟨self_mem_component.mp ?_, congrArg Finset.card h⟩
      rw [h]
      simp
  unfold componentProbability
  simp_rw [he]
  exact largestOn_probability (s := ancestors F v ∪ descendants F v) (by simp)

theorem recordExpectation_one (F : Forest) :
    recordExpectation F 1 = ∑ v : Vertex F, 1 / (level F v : ℝ) := by
  rw [recordExpectation_eq_mean]
  simp_rw [one_pow, records, sum_filter, uniformMean_sum]
  exact sum_congr rfl (fun v _ => record_probability v)

/-! ### Exact shapes and comparison events

A possible piece contains its root and all the intervening vertices on
paths to its members. Only the labels at the lower boundary and on the
paths just described (including the ancestors of the root) are restricted.
-/

def IsPiece (F : Forest) (v : Vertex F) (s : Finset (Vertex F)) : Prop :=
  v ∈ s ∧ s ⊆ descendants F v ∧
    ∀ w ∈ s, ∀ u, Ancestor F v u → Ancestor F u w → u ∈ s

def lowerRanks (F : Forest) (v : Vertex F) (s : Finset (Vertex F)) : Finset (Vertex F) :=
  (ancestors F v ∪ s).erase v

def boundary (F : Forest) (s : Finset (Vertex F)) : Finset (Vertex F) :=
  univ.filter fun w => w ∉ s ∧ ∃ u ∈ s, Parent F u w

@[simp] theorem mem_boundary {s : Finset (Vertex F)} {w : Vertex F} :
    w ∈ boundary F s ↔ w ∉ s ∧ ∃ u ∈ s, Parent F u w := by
  simp [boundary]

theorem component_isPiece {σ : Labelling F} {v : Vertex F} (hv : IsRecord σ v) :
    IsPiece F v (component σ v) := by
  refine ⟨self_mem_component.mpr hv, component_subset_descendants σ v, ?_⟩
  intro w hw u hvu huw
  exact mem_component.mpr ⟨hvu,
    fun a ha => (mem_component.mp hw).2 _ (ancestor_trans ha huw)⟩

theorem IsPiece.comparison_sets {s : Finset (Vertex F)} {v : Vertex F} (hs : IsPiece F v s) :
    v ∉ lowerRanks F v s ∧ v ∉ boundary F s ∧ Disjoint (lowerRanks F v s) (boundary F s) := by
  refine ⟨notMem_erase _ _, fun h => (mem_boundary.mp h).1 hs.1, ?_⟩
  rw [Finset.disjoint_left]
  intro w hw hb
  obtain ⟨hne, hw'⟩ := mem_erase.mp hw
  obtain ⟨outside, u, hu, hp⟩ := mem_boundary.mp hb
  have hwa := mem_ancestors.mp ((mem_union.mp hw').resolve_right outside)
  exact hne (ancestor_antisymm hwa (ancestor_trans (mem_descendants.mp (hs.2.1 hu)) hp.1))

theorem component_eq_iff_comparisons (σ : Labelling F) {v : Vertex F}
    {s : Finset (Vertex F)} (hs : IsPiece F v s) :
    component σ v = s ↔
      (∀ u ∈ lowerRanks F v s, σ u < σ v) ∧ (∀ w ∈ boundary F s, σ v < σ w) := by
  constructor
  · rintro rfl
    have hv := self_mem_component.mp hs.1
    constructor
    · intro u hu
      obtain ⟨hne, hm⟩ := mem_erase.mp hu
      rcases mem_union.mp hm with ha | hc
      · exact hv u (mem_ancestors.mp ha) hne
      · exact lt_of_le_of_ne ((mem_component.mp hc).2 _ (ancestor_refl F u)) (σ.injective.ne hne)
    · intro w hw
      obtain ⟨outside, u, hu, hp⟩ := mem_boundary.mp hw
      refine lt_of_not_ge fun hle => outside (mem_component.mpr ?_)
      have hu' := mem_component.mp hu
      refine ⟨ancestor_trans hu'.1 hp.1, ?_⟩
      intro a ha
      by_cases he : a = w
      · exact he.symm ▸ hle
      · exact hu'.2 a (ancestor_of_parent hp ha he)
  · rintro ⟨below, above⟩
    apply Finset.Subset.antisymm
    · intro w hw
      have walk := kept_path_to_vertex σ w
      rw [leader_eq_iff.mpr (mem_component.mp hw)] at walk
      clear hw
      induction walk with
      | refl => exact hs.1
      | @tail a b _ kept ih =>
        by_contra hnot
        have hb : b ∈ boundary F s := mem_boundary.mpr ⟨hnot, a, ih, kept.1⟩
        apply kept.2
        intro u hu hne
        have hua := ancestor_of_parent kept.1 hu hne
        have hva := mem_descendants.mp (hs.2.1 ih)
        by_cases he : u = v
        · exact he.symm ▸ above b hb
        have hm : u ∈ ancestors F v ∪ s := by
          rcases ancestor_chain hua hva with h | h
          · exact mem_union_left _ (mem_ancestors.mpr h)
          · exact mem_union_right _ (hs.2.2 a ih u h hua)
        exact lt_trans (below u (mem_erase.mpr ⟨he, hm⟩)) (above b hb)
    · intro w hw
      have hvw := mem_descendants.mp (hs.2.1 hw)
      refine mem_component.mpr ⟨hvw, ?_⟩
      intro u hu
      by_cases he : u = v
      · exact le_of_eq (congrArg σ he)
      apply le_of_lt (below u (mem_erase.mpr ⟨he, ?_⟩))
      rcases ancestor_chain hu hvw with h | h
      · exact mem_union_left _ (mem_ancestors.mpr h)
      · exact mem_union_right _ (hs.2.2 w hw u h hu)

/-- The right-hand side is in the `Nat.card` form used by the
comparison-event counting theorem. -/
theorem piece_probability_eq_comparison_count {v : Vertex F} {s : Finset (Vertex F)}
    (hs : IsPiece F v s) :
    eventProbability F (fun σ => component σ v = s) =
      (Nat.card {σ : Labelling F // (∀ u ∈ lowerRanks F v s, σ u < σ v) ∧
         (∀ w ∈ boundary F s, σ v < σ w)} : ℝ) / ((order F).factorial : ℝ) := by
  simp_rw [component_eq_iff_comparisons _ hs]
  rw [eventProbability_eq_count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  apply Finset.card_equiv (Equiv.refl _)
  intro σ
  simp

/-- Place the distinguished vertex after `s` and before its complement.
An arbitrary reference labelling breaks ties inside both groups. -/
theorem exists_rank_threshold (v : Vertex F) (s : Finset (Vertex F)) (hv : v ∉ s) :
    ∃ σ : Labelling F, (∀ u ∈ s, σ u < σ v) ∧ (∀ w ∉ s, w ≠ v → σ v < σ w) := by
  obtain ⟨base⟩ := labellingNonempty F
  let group (u : Vertex F) : ℕ := if u ∈ s then 0 else if u = v then 1 else 2
  let key (u : Vertex F) : ℕ ×ₗ Fin (order F) := toLex (group u, base u)
  have hinj : Function.Injective key := by
    intro a b he
    exact base.injective (congrArg (fun p => (ofLex p).2) he)
  let localOrder : LinearOrder (Vertex F) := LinearOrder.lift' key hinj
  let rank := (Fintype.orderIsoFinOfCardEq (Vertex F) (card_vertex F)).symm
  have ordered {a b} (hab : group a < group b) : rank a < rank b :=
    rank.strictMono (show key a < key b from Prod.Lex.left _ _ hab)
  refine ⟨rank.toEquiv, ?_, ?_⟩
  · intro u hu
    apply ordered
    simp [group, hu, hv]
  · intro w hw ne
    apply ordered
    simp [group, hw, ne, hv]

theorem IsPiece.realizable {v : Vertex F} {s : Finset (Vertex F)} (hs : IsPiece F v s) :
    ∃ σ : Labelling F, component σ v = s := by
  obtain ⟨ha, hb, hd⟩ := hs.comparison_sets
  obtain ⟨σ, below, above⟩ := exists_rank_threshold v _ ha
  refine ⟨σ, (component_eq_iff_comparisons σ hs).mpr ⟨below, ?_⟩⟩
  intro w hw
  exact above w (fun h => disjoint_left.mp hd h hw) (fun he => hb (he ▸ hw))

theorem exists_piece_card (v : Vertex F) {k : ℕ} (hpos : 0 < k)
    (hle : k ≤ (descendants F v).card) : ∃ s, IsPiece F v s ∧ s.card = k := by
  have shrink (s : Finset (Vertex F)) (hs : IsPiece F v s) (h : k ≤ s.card) :
      ∃ t, IsPiece F v t ∧ t.card = k := by
    induction hn : s.card using Nat.strong_induction_on generalizing s with
    | ind n ih =>
      by_cases he : s.card = k
      · exact ⟨s, hs, he⟩
      have hex : (s.erase v).Nonempty := by
        rw [← card_pos, card_erase_of_mem hs.1]
        omega
      obtain ⟨w, hw, maximal⟩ := (s.erase v).exists_max_image (level F) hex
      obtain ⟨hne, hws⟩ := mem_erase.mp hw
      have valid : IsPiece F v (s.erase w) := by
        refine ⟨mem_erase.mpr ⟨hne.symm, hs.1⟩,
          (erase_subset _ _).trans hs.2.1, ?_⟩
        intro x hx u hu hux
        obtain ⟨hxw, hxs⟩ := mem_erase.mp hx
        refine mem_erase.mpr ⟨?_, hs.2.2 x hxs u hu hux⟩
        rintro rfl
        have hxv : x ≠ v := fun heq => hne (ancestor_antisymm (heq ▸ hux) hu)
        exact (maximal x (mem_erase.mpr ⟨hxv, hxs⟩)).not_gt (level_lt hux hxw.symm)
      have hcard := card_erase_of_mem hws
      exact ih (s.erase w).card (by omega) (s := s.erase w) valid (by omega) rfl
  exact shrink (descendants F v) ⟨by simp, fun _ h => h,
    fun _ _ _ h _ => mem_descendants.mpr h⟩ hle

theorem eventProbability_pos_iff (F : Forest) (event : Labelling F → Prop) :
    0 < eventProbability F event ↔ ∃ σ, event σ := by
  rw [eventProbability_eq_count]
  have den : 0 < ((order F).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [lt_div_iff₀ den, zero_mul, Nat.cast_pos, card_pos]
  simp [Finset.Nonempty]

theorem componentProbability_pos_iff (v : Vertex F) (k : ℕ) :
    0 < componentProbability F v k ↔ 0 < k ∧ k ≤ (descendants F v).card := by
  rw [componentProbability, eventProbability_pos_iff]
  constructor
  · rintro ⟨σ, hr, rfl⟩
    exact ⟨component_pos_iff.mpr hr, card_le_card (component_subset_descendants σ v)⟩
  · rintro ⟨hpos, hle⟩
    obtain ⟨s, hs, hc⟩ := exists_piece_card v hpos hle
    obtain ⟨σ, he⟩ := hs.realizable
    exact ⟨σ, self_mem_component.mp (he.symm ▸ hs.1), (congrArg Finset.card he).trans hc⟩

theorem componentProbability_nonneg (v : Vertex F) (k : ℕ) :
    0 ≤ componentProbability F v k := by
  rw [componentProbability, eventProbability_eq_count]
  positivity

theorem componentProbability_of_card_lt (v : Vertex F) {k : ℕ}
    (hk : (descendants F v).card < k) : componentProbability F v k = 0 :=
  le_antisymm (not_lt.mp (fun h => hk.not_ge ((componentProbability_pos_iff v k).mp h).2))
    (componentProbability_nonneg v k)

theorem expectedCount_pos_iff (F : Forest) (k : ℕ) :
    0 < expectedCount F k ↔ 0 < k ∧ ∃ v : Vertex F, k ≤ (descendants F v).card := by
  rw [expectedCount_eq_sum]
  constructor
  · intro h
    by_contra hn
    apply h.ne'
    apply sum_eq_zero
    intro v _
    refine le_antisymm (not_lt.mp ?_) (componentProbability_nonneg v k)
    intro hv
    obtain ⟨hp, hle⟩ := (componentProbability_pos_iff v k).mp hv
    exact hn ⟨hp, v, hle⟩
  · rintro ⟨hp, v, hle⟩
    exact lt_of_lt_of_le ((componentProbability_pos_iff v k).mpr ⟨hp, hle⟩)
      (single_le_sum (fun w _ => componentProbability_nonneg w k) (mem_univ v))

@[simp] theorem descendants_new_root (F : Forest) :
    descendants (root F) none = univ := by
  apply Finset.eq_univ_of_forall
  intro v
  apply mem_descendants.mpr
  cases v <;> exact True.intro

theorem expectedCount_root_pos_iff (F : Forest) (k : ℕ) :
    0 < expectedCount (root F) k ↔ 0 < k ∧ k ≤ order (root F) := by
  rw [expectedCount_pos_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨v, hv⟩
    exact hv.trans (by simpa using card_le_univ (descendants (root F) v))
  · intro hk
    exact ⟨none, by simpa using hk⟩

theorem expectedCount_root_full (F : Forest) :
    expectedCount (root F) (order (root F)) = 1 / (order (root F) : ℝ) := by
  rw [expectedCount_eq_sum]
  calc
    _ = componentProbability (root F) none (order (root F)) := by
      apply sum_eq_single_of_mem (none : Vertex (root F)) (mem_univ _)
      intro v _ ne
      apply componentProbability_of_card_lt
      rw [← card_vertex, ← card_univ]
      apply card_lt_card
      refine ⟨subset_univ _, ?_⟩
      intro ha
      have h := mem_descendants.mp (ha (mem_univ (none : Vertex (root F))))
      exact ne ((isRoot_root_iff (F := F) none).mpr rfl v h)
    _ = _ := by simpa using full_component_probability (F := root F) none

theorem IsPiece.card_lowerRanks {s : Finset (Vertex F)} {v : Vertex F}
    (hs : IsPiece F v s) :
    (lowerRanks F v s).card + 2 = level F v + s.card := by
  have inter : ancestors F v ∩ s = {v} := by
    ext w
    rw [mem_inter, mem_ancestors, mem_singleton]
    exact ⟨fun h => ancestor_antisymm h.1 (mem_descendants.mp (hs.2.1 h.2)),
      fun h => h.symm ▸ ⟨ancestor_refl F v, hs.1⟩⟩
  have hc := card_union_add_card_inter (ancestors F v) s
  rw [inter, card_singleton] at hc
  have he := card_erase_add_one (mem_union_right (ancestors F v) hs.1)
  unfold lowerRanks level
  omega

/-- Distinct possible vertex sets give mutually exclusive events. -/
def pieces (F : Forest) (v : Vertex F) (k : ℕ) : Finset (Finset (Vertex F)) :=
  (descendants F v).powerset.filter fun s => IsPiece F v s ∧ s.card = k

@[simp] theorem mem_pieces {v : Vertex F} {s : Finset (Vertex F)} {k : ℕ} :
    s ∈ pieces F v k ↔ IsPiece F v s ∧ s.card = k := by
  rw [pieces, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.1.2.1, h⟩⟩

theorem componentProbability_eq_sum_pieces (v : Vertex F) (k : ℕ) :
    componentProbability F v k =
      ∑ s ∈ pieces F v k, eventProbability F (fun σ => component σ v = s) := by
  unfold componentProbability eventProbability
  rw [← uniformMean_sum]
  congr 1
  funext σ
  have hm : component σ v ∈ pieces F v k ↔ IsRecord σ v ∧ (component σ v).card = k := by
    rw [mem_pieces]
    exact and_congr_left fun _ =>
      ⟨fun h => self_mem_component.mp h.1, component_isPiece⟩
  have term (s : Finset (Vertex F)) :
      (@ite ℝ (component σ v = s) (Classical.propDecidable _) 1 0) =
      (if component σ v = s then (1 : ℝ) else 0) := by
    by_cases he : component σ v = s <;> simp [he]
  simp_rw [term]
  rw [sum_ite_eq _ _ (fun _ => (1 : ℝ))]
  by_cases event : IsRecord σ v ∧ (component σ v).card = k
  · rw [ite_eq_left event, ite_eq_left (hm.mpr event)]
  · rw [ite_eq_right event, ite_eq_right (mt hm.mp event)]

/-- Probability of one specified piece under the actual uniform labelling. -/
theorem piece_probability_integral {v : Vertex F} {s : Finset (Vertex F)}
    (hs : IsPiece F v s) :
    eventProbability F (fun σ => component σ v = s) =
      ∫ y in (0 : ℝ)..1, y ^ (level F v + s.card - 2) * (1 - y) ^ (boundary F s).card := by
  obtain ⟨low, high, disjoint⟩ := hs.comparison_sets
  have count : (lowerRanks F v s).card = level F v + s.card - 2 := by
    have := hs.card_lowerRanks
    omega
  rw [piece_probability_eq_comparison_count hs, ← count]
  exact comparison_event_integral (card_vertex F) _ _ v low high disjoint

/-- The component probability in (1), expressed as a sum over all possible
descendant ideals with their individual boundary counts. -/
theorem component_probability_integrals (v : Vertex F) (k : ℕ) :
    componentProbability F v k =
      ∑ s ∈ pieces F v k,
        ∫ y in (0 : ℝ)..1, y ^ (level F v + k - 2) * (1 - y) ^ (boundary F s).card := by
  rw [componentProbability_eq_sum_pieces]
  apply sum_congr rfl
  intro s hs
  obtain ⟨valid, size⟩ := mem_pieces.mp hs
  simpa only [size] using piece_probability_integral valid

end Sidep.Bonsai
