module

public import Quota.Blocks

/-!
The two-ring construction of Theorem 3 of *Weakly external colourings
with a vertex-set quota*. The quota obstruction works for `r ≥ 3`;
evenness is needed only for the bipartition. This file treats the
combinatorial assertions, independently of the planar drawing.
-/

@[expose] public section

namespace Sidep.Quota.Prism

/-- Each block has two vertices of each kind. A `leaf` is a private
vertex of degree two, not a terminal of a ring. -/
inductive Kind
  | hub
  | leaf
  | terminal
  deriving DecidableEq

instance : Fintype Kind where
  elems := {.hub, .leaf, .terminal}
  complete kind := by cases kind <;> simp

/-- `(i, .terminal, false)` and `(i, .terminal, true)` are `xᵢ` and `yᵢ`. -/
abbrev Vertex (r : ℕ) := Fin r × Kind × Bool

theorem order (r : ℕ) : Fintype.card (Vertex r) = 6 * r := by
  have kinds : Fintype.card Kind = 3 := by decide
  simp [Vertex, kinds, Nat.mul_comm]

variable {r : ℕ}

/-- Successor in the common cyclic ordering of the two rings. -/
def nextIndex (i : Fin r) : Fin r :=
  if h : i.val + 1 < r then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

def prevIndex (i : Fin r) : Fin r :=
  if h : i.val = 0 then ⟨r - 1, by omega⟩ else ⟨i.val - 1, by omega⟩

theorem nextIndex_eq_iff (i j : Fin r) :
    nextIndex i = j ↔ i.val + 1 = j.val ∨ (i.val + 1 = r ∧ j.val = 0) := by
  rw [Fin.ext_iff]
  unfold nextIndex
  split <;> simp only <;> omega

theorem prevIndex_eq_iff (i j : Fin r) : prevIndex i = j ↔ nextIndex j = i := by
  rw [nextIndex_eq_iff, Fin.ext_iff]
  unfold prevIndex
  split <;> simp only <;> omega

theorem nextIndex_ne_self (hr : 3 ≤ r) (i : Fin r) : nextIndex i ≠ i := by
  rw [ne_eq, nextIndex_eq_iff]
  omega

theorem nextIndex_ne_prevIndex (hr : 3 ≤ r) (i : Fin r) : nextIndex i ≠ prevIndex i := by
  intro same
  have step := (nextIndex_eq_iff i (prevIndex i)).mp same
  have back := (nextIndex_eq_iff (prevIndex i) i).mp ((prevIndex_eq_iff i _).mp rfl)
  omega

/-- Inside a block precisely the hubs and non-hubs are joined. Between
blocks the only edges are cyclic steps between equally tagged terminals.
The inequality keeps the definition loopless even at `r = 1`. -/
def graph (r : ℕ) : SimpleGraph (Vertex r) where
  Adj u v :=
    (u.1 = v.1 ∧ ((u.2.1 = .hub ∧ v.2.1 ≠ .hub) ∨ (v.2.1 = .hub ∧ u.2.1 ≠ .hub))) ∨
    (u.2.1 = .terminal ∧ v.2.1 = .terminal ∧ u.2.2 = v.2.2 ∧ u.1 ≠ v.1 ∧
      (nextIndex u.1 = v.1 ∨ nextIndex v.1 = u.1))
  symm := ⟨by
    rintro u v (⟨same, sides⟩ | ⟨left, right, tag, different, step⟩)
    · exact Or.inl ⟨same.symm, sides.symm⟩
    · exact Or.inr ⟨right, left, tag.symm, different.symm, step.symm⟩⟩
  loopless := ⟨by intro u; simp⟩

instance (r : ℕ) : DecidableRel (graph r).Adj := by
  unfold graph
  infer_instance

theorem adj_iff (u v : Vertex r) : (graph r).Adj u v ↔
    (u.1 = v.1 ∧ ((u.2.1 = .hub ∧ v.2.1 ≠ .hub) ∨ (v.2.1 = .hub ∧ u.2.1 ≠ .hub))) ∨
    (u.2.1 = .terminal ∧ v.2.1 = .terminal ∧ u.2.2 = v.2.2 ∧ u.1 ≠ v.1 ∧
      (nextIndex u.1 = v.1 ∨ nextIndex v.1 = u.1)) := Iff.rfl

/-- Both vertices of a given kind in a single block. -/
def pair (i : Fin r) (kind : Kind) : Finset (Vertex r) :=
  {(i, kind, false), (i, kind, true)}

@[simp] theorem mem_pair (v : Vertex r) (i : Fin r) (kind : Kind) :
    v ∈ pair i kind ↔ v.1 = i ∧ v.2.1 = kind := by
  rcases v with ⟨j, other, tag⟩
  cases tag <;> simp [pair]

@[simp] theorem card_pair (i : Fin r) (kind : Kind) : (pair i kind).card = 2 :=
  Finset.card_pair (by simp)

theorem pair_forall {i : Fin r} {kind : Kind} {p : Vertex r → Prop}
    (both : ∀ tag, p (i, kind, tag)) : ∀ v ∈ pair i kind, p v := by
  intro v hv
  simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> exact both _

theorem mem_block (v : Vertex r) (i : Fin r) :
    v ∈ pair i .hub ∪ (pair i .leaf ∪ pair i .terminal) ↔ v.1 = i := by
  rcases v with ⟨j, kind, tag⟩
  cases kind <;> simp

/-- Only terminals have neighbours outside their block. -/
def ring (v : Vertex r) : Finset (Vertex r) :=
  if v.2.1 = .terminal then
    {(nextIndex v.1, .terminal, v.2.2), (prevIndex v.1, .terminal, v.2.2)}
  else ∅

theorem mem_ring (u v : Vertex r) : v ∈ ring u ↔
    u.2.1 = .terminal ∧ v.2.1 = .terminal ∧ u.2.2 = v.2.2 ∧
      (nextIndex u.1 = v.1 ∨ nextIndex v.1 = u.1) := by
  rcases u with ⟨i, left, a⟩
  rcases v with ⟨j, right, b⟩
  by_cases terminal : left = .terminal
  · simp [ring, terminal, ← prevIndex_eq_iff i j]
    grind
  · simp [ring, terminal]

theorem ring_card (hr : 3 ≤ r) (i : Fin r) (tag : Bool) :
    (ring (i, .terminal, tag)).card = 2 := by
  simp [ring, nextIndex_ne_prevIndex hr i]

theorem ring_union_card (hr : 3 ≤ r) (i : Fin r) :
    ((pair i .terminal).biUnion ring).card = 4 := by
  have separate : Disjoint (ring (i, .terminal, false)) (ring (i, .terminal, true)) := by
    simp [Finset.disjoint_left, ring, or_imp]
  rw [pair, Finset.biUnion_insert, Finset.singleton_biUnion,
    Finset.card_union_of_disjoint separate, ring_card hr, ring_card hr]

theorem hub_neighbors (i : Fin r) (tag : Bool) :
    (graph r).neighborFinset (i, .hub, tag) = pair i .leaf ∪ pair i .terminal := by
  apply Finset.ext
  rintro ⟨j, kind, other⟩
  cases kind <;> simp [adj_iff, eq_comm]

theorem leaf_neighbors (i : Fin r) (tag : Bool) :
    (graph r).neighborFinset (i, .leaf, tag) = pair i .hub := by
  ext v
  simp [adj_iff, eq_comm]

theorem terminal_neighbors (hr : 3 ≤ r) (i : Fin r) (tag : Bool) :
    (graph r).neighborFinset (i, .terminal, tag) = pair i .hub ∪ ring (i, .terminal, tag) := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, adj_iff, Finset.mem_union, mem_pair, mem_ring]
  have := nextIndex_ne_self hr i
  grind

/-- The two-ring graph satisfies every structural hypothesis of Lemma 2. -/
def blocks (hr : 3 ≤ r) : Blocks (graph r) (Fin r) where
  hubs i := pair i .hub
  privates i := pair i .leaf
  terminals i := pair i .terminal
  ring := ring
  cardHubs i := card_pair i _
  cardPrivates i := card_pair i _
  cardTerminals i := Or.inl (card_pair i _)
  disjointSides := by intro i; simp [Finset.disjoint_left]
  disjointLeaves := by intro i; simp [Finset.disjoint_left]
  disjointBlocks := by
    intro i j different
    apply Finset.disjoint_left.mpr
    intro v left right
    exact different (((mem_block v i).mp left).symm.trans ((mem_block v j).mp right))
  cover v := ⟨v.1, (mem_block v v.1).mpr rfl⟩
  hubNeighbors i := pair_forall (hub_neighbors i)
  privateNeighbors i := pair_forall (leaf_neighbors i)
  terminalNeighbors i := pair_forall (terminal_neighbors hr i)
  ringDegree i := pair_forall (ring_card hr i)
  ringTargets := by
    intro i v _ w neighbor
    exact ⟨w.1, (mem_pair w _ _).mpr ⟨rfl, ((mem_ring v w).mp neighbor).2.1⟩⟩
  wide i := by rw [ring_union_card hr]; decide
  noDominator := by
    intro i
    apply pair_forall
    intro tag
    exact ⟨(i, .terminal, !tag), by simp, by simp, by simp [mem_ring]⟩

theorem hub_degree (i : Fin r) (tag : Bool) : (graph r).degree (i, .hub, tag) = 4 := by
  have separate : Disjoint (pair i .leaf) (pair i .terminal) := by
    simp [Finset.disjoint_left]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hub_neighbors,
    Finset.card_union_of_disjoint separate, card_pair, card_pair]

theorem leaf_degree (i : Fin r) (tag : Bool) : (graph r).degree (i, .leaf, tag) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, leaf_neighbors, card_pair]

theorem terminal_degree (hr : 3 ≤ r) (i : Fin r) (tag : Bool) :
    (graph r).degree (i, .terminal, tag) = 4 := by
  have separate : Disjoint (pair i .hub) (ring (i, .terminal, tag)) := by
    apply Finset.disjoint_left.mpr
    intro v hub
    simp [mem_ring, ((mem_pair v i .hub).mp hub).2]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, terminal_neighbors hr,
    Finset.card_union_of_disjoint separate, card_pair, ring_card hr]

theorem degrees (hr : 3 ≤ r) (v : Vertex r) :
    (graph r).degree v = 2 ∨ (graph r).degree v = 4 := by
  rcases v with ⟨i, kind, tag⟩
  cases kind <;> simp [hub_degree, leaf_degree, terminal_degree hr]

theorem max_degree (hr : 3 ≤ r) : (graph r).maxDegree = 4 := by
  apply le_antisymm
  · apply (graph r).maxDegree_le_of_forall_degree_le
    intro v
    have := degrees hr v
    omega
  · let first : Fin r := ⟨0, by omega⟩
    exact (hub_degree first false).symm.le.trans ((graph r).degree_le_maxDegree _)

-- Reach every block along the x-ring, then enter the block via a hub.
private theorem reach_terminal (positive : 0 < r) (i : Fin r) :
    Relation.ReflTransGen (graph r).Adj (⟨0, positive⟩, .terminal, false)
      (i, .terminal, false) := by
  rcases i with ⟨index, bound⟩
  induction index with
  | zero => exact .refl
  | succ index previous =>
    refine (previous (by omega)).tail ?_
    rw [adj_iff]
    exact Or.inr ⟨rfl, rfl, rfl, by simp, Or.inl ((nextIndex_eq_iff _ _).mpr (Or.inl rfl))⟩

private theorem reach_in_block (i : Fin r) (kind : Kind) (tag : Bool) :
    Relation.ReflTransGen (graph r).Adj (i, .terminal, false) (i, kind, tag) := by
  have first : (graph r).Adj (i, .terminal, false) (i, .hub, false) := by simp [adj_iff]
  cases kind with
  | hub => exact .single (by simp [adj_iff])
  | leaf | terminal => exact (Relation.ReflTransGen.single first).tail (by simp [adj_iff])

/-- Nonempty and connected by finite chains of edges. This is the
reachability formulation of `SimpleGraph.reachable_iff_reflTransGen`. -/
theorem connected (hr : 3 ≤ r) :
    Nonempty (Vertex r) ∧ ∀ u v, Relation.ReflTransGen (graph r).Adj u v := by
  let first : Vertex r := (⟨0, by omega⟩, .terminal, false)
  have reach (v : Vertex r) : Relation.ReflTransGen (graph r).Adj first v :=
    (reach_terminal (by omega) v.1).trans (reach_in_block v.1 v.2.1 v.2.2)
  let _ : Std.Symm (graph r).Adj := (graph r).symm
  exact ⟨⟨first⟩, fun u v => (Std.Symm.symm _ _ (reach u)).trans (reach v)⟩

/-- The non-hubs take the parity of the block and the hubs take its opposite. -/
def colour (v : Vertex r) : Fin 2 :=
  ⟨(v.1.val + if v.2.1 = .hub then 1 else 0) % 2, Nat.mod_lt _ (by decide)⟩

theorem colour_diff (even : Even r) {u v : Vertex r} (edge : (graph r).Adj u v) :
    colour u ≠ colour v := by
  intro same
  have parity := congrArg Fin.val same
  rcases (adj_iff u v).mp edge with ⟨block, sides⟩ | ⟨left, right, _, _, step⟩
  · rcases sides with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;> simp [colour, block, hu, hv] at parity <;> omega
  · obtain ⟨half, size⟩ := even
    simp [colour, left, right] at parity
    simp only [nextIndex_eq_iff] at step
    omega

/-- A proper two-colouring, expressed as Mathlib's defining graph homomorphism. -/
def bipartition (even : Even r) : (graph r) →g SimpleGraph.completeGraph (Fin 2) :=
  ⟨colour, fun {_ _} => colour_diff even⟩

theorem bipartite (even : Even r) :
    Nonempty ((graph r) →g SimpleGraph.completeGraph (Fin 2)) :=
  ⟨bipartition even⟩

/-- The marked region consists of all hubs and terminals. -/
def region (r : ℕ) : Finset (Vertex r) :=
  Finset.univ.filter fun v => v.2.1 ≠ .leaf

@[simp] theorem mem_region (v : Vertex r) : v ∈ region r ↔ v.2.1 ≠ .leaf := by
  simp [region]

/-- Start with the hubs positive, then reverse each block in `flipped`. -/
def positives (flipped : Finset (Fin r)) : Finset (Vertex r) :=
  Finset.univ.filter fun v => (v.2.1 = .hub ↔ v.1 ∉ flipped)

@[simp] theorem mem_positives (v : Vertex r) (flipped : Finset (Fin r)) :
    v ∈ positives flipped ↔ (v.2.1 = .hub ↔ v.1 ∉ flipped) := by
  simp [positives]

/-- All edges inside a block have opposite signs. Only the two ring
neighbours of a terminal can have its own sign. -/
theorem external (hr : 3 ≤ r) (flipped : Finset (Fin r)) :
    weaklyExternal (graph r) (positives flipped) := by
  intro v
  have sameOnRing : (graph r).neighborFinset v ∩
      (if v ∈ positives flipped then positives flipped else (positives flipped)ᶜ) ⊆ ring v := by
    intro w hw
    obtain ⟨edge, same⟩ := Finset.mem_inter.mp hw
    rw [SimpleGraph.mem_neighborFinset, adj_iff] at edge
    rcases edge with ⟨block, sides⟩ | ⟨left, right, tag, _, step⟩
    · rcases sides with ⟨hv, hw⟩ | ⟨hw, hv⟩ <;>
        by_cases reversed : w.1 ∈ flipped <;> simp [block, hv, hw, reversed] at same
    · exact (mem_ring v w).mpr ⟨left, right, tag, step⟩
  refine (Finset.card_le_card sameOnRing).trans ?_
  rcases v with ⟨i, kind, tag⟩
  cases kind with
  | hub | leaf => simp [ring]
  | terminal => rw [ring_card hr, terminal_degree hr]

private theorem count_pair (i : Fin r) (kind : Kind) (selected : Finset (Vertex r)) :
    (pair i kind ∩ selected).card =
      (if (i, kind, false) ∈ selected then 1 else 0) +
      (if (i, kind, true) ∈ selected then 1 else 0) := by
  rw [← Finset.filter_mem_eq_inter, Finset.card_filter, pair, Finset.sum_insert (by simp),
    Finset.sum_singleton]

private theorem count_block (hr : 3 ≤ r) (i : Fin r) (selected : Finset (Vertex r)) :
    ((blocks hr).vertices i ∩ selected).card = (pair i .hub ∩ selected).card +
      ((pair i .leaf ∩ selected).card + (pair i .terminal ∩ selected).card) := by
  simp only [← Finset.filter_mem_eq_inter, Finset.card_filter]
  rw [Blocks.vertices, Finset.sum_union ((blocks hr).disjointSides i),
    Finset.sum_union ((blocks hr).disjointLeaves i)]
  rfl

theorem region_card (hr : 3 ≤ r) : (region r).card = 4 * r := by
  rw [← (blocks hr).sum_inter]
  simp [count_block, count_pair, Nat.mul_comm]

theorem quota (hr : 3 ≤ r) : (region r).card / 2 = 2 * r := by
  rw [region_card hr]
  omega

/-- Each flip replaces two positive hubs by the four opposite vertices. -/
theorem positives_card (hr : 3 ≤ r) (flipped : Finset (Fin r)) :
    (positives flipped).card = 2 * r + 2 * flipped.card := by
  have perBlock (i : Fin r) : ((blocks hr).vertices i ∩ positives flipped).card =
      2 + (if i ∈ flipped then 2 else 0) := by
    by_cases reversed : i ∈ flipped <;> simp [count_block, count_pair, reversed]
  rw [← (blocks hr).sum_inter]
  simp_rw [perBlock]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp [Nat.mul_comm]

/-- Every block contributes exactly two positives to the region in either orientation. -/
theorem spend (hr : 3 ≤ r) (flipped : Finset (Fin r)) :
    (region r ∩ positives flipped).card = 2 * r := by
  have perBlock (i : Fin r) : ((blocks hr).vertices i ∩ (region r ∩ positives flipped)).card = 2 := by
    by_cases reversed : i ∈ flipped <;> simp [count_block, count_pair, reversed]
  rw [← (blocks hr).sum_inter, Finset.sum_const_nat (fun i _ => perBlock i)]
  simp [Nat.mul_comm]

theorem lower_endpoint (hr : 3 ≤ r) :
    attainable (weaklyExternal (graph r)) (region r) (2 * r) (2 * r) := by
  refine ⟨positives ∅, external hr _, ?_, (spend hr _).le⟩
  simp [positives_card hr]

theorem upper_endpoint (hr : 3 ≤ r) :
    attainable (weaklyExternal (graph r)) (region r) (2 * r) (2 * r + 2) := by
  let first : Fin r := ⟨0, by omega⟩
  refine ⟨positives {first}, external hr _, ?_, (spend hr _).le⟩
  simp [positives_card hr]

theorem forbidden (hr : 3 ≤ r) :
    ¬ attainable (weaklyExternal (graph r)) (region r) (2 * r) (2 * r + 1) := by
  have covered (i : Fin r) : (blocks hr).hubs i ∪ (blocks hr).terminals i ⊆ region r := by
    intro v member
    change v ∈ pair i .hub ∪ pair i .terminal at member
    simp only [Finset.mem_union, mem_pair] at member
    rcases member with ⟨_, hub⟩ | ⟨_, terminal⟩
    · simp [hub]
    · simp [terminal]
  simpa only [Fintype.card_fin] using (blocks hr).forbidden (region r) covered

theorem gap (hr : 3 ≤ r) :
    ¬ interval (attainable (weaklyExternal (graph r)) (region r) (2 * r)) := by
  intro consecutive
  exact forbidden hr (consecutive.2 _ _ (2 * r + 1)
    (lower_endpoint hr) (upper_endpoint hr) (by omega) (by omega))

/-- The combinatorial conclusions of Theorem 3, for the explicit graph and region. -/
theorem counterexample (hr : 4 ≤ r) (even : Even r) :
    Fintype.card (Vertex r) = 6 * r ∧
    (Nonempty (Vertex r) ∧ ∀ u v, Relation.ReflTransGen (graph r).Adj u v) ∧
    Nonempty ((graph r) →g SimpleGraph.completeGraph (Fin 2)) ∧
    (∀ v, (graph r).degree v = 2 ∨ (graph r).degree v = 4) ∧
    (graph r).maxDegree = 4 ∧ (region r).card = 4 * r ∧ (region r).card / 2 = 2 * r ∧
    ¬ interval (attainable (weaklyExternal (graph r)) (region r) (2 * r)) := by
  have enough : 3 ≤ r := by omega
  exact ⟨order r, connected enough, bipartite even, degrees enough, max_degree enough,
    region_card enough, quota enough, gap enough⟩

#print axioms blocks
#print axioms connected
#print axioms bipartite
#print axioms lower_endpoint
#print axioms upper_endpoint
#print axioms forbidden
#print axioms gap
#print axioms counterexample

end Sidep.Quota.Prism
