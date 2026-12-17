module

public import Quota

/-!
Lemma 2 of *Weakly external colourings with a vertex-set quota*.
The blocks partition the vertices of the given simple graph. All local
colour constraints below are consequences of `weaklyExternal` on that graph.
-/

@[expose] public section

namespace Sidep.Quota

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The rows `ring v` describe the additional neighbours of each terminal
in the 2-regular graph R. Only rows at terminals matter. They may include
terminals of the same block; symmetry and looplessness come from `graph`. -/
structure Blocks (graph : SimpleGraph V) [DecidableRel graph.Adj] (ι : Type*) where
  hubs : ι → Finset V
  privates : ι → Finset V
  terminals : ι → Finset V
  ring : V → Finset V
  cardHubs : ∀ i, (hubs i).card = 2
  cardPrivates : ∀ i, (privates i).card = 2
  cardTerminals : ∀ i, (terminals i).card = 2 ∨ (terminals i).card = 3
  disjointSides : ∀ i, Disjoint (hubs i) (privates i ∪ terminals i)
  disjointLeaves : ∀ i, Disjoint (privates i) (terminals i)
  disjointBlocks : ∀ i j, i ≠ j →
    Disjoint (hubs i ∪ (privates i ∪ terminals i)) (hubs j ∪ (privates j ∪ terminals j))
  cover : ∀ v, ∃ i, v ∈ hubs i ∪ (privates i ∪ terminals i)
  hubNeighbors : ∀ i, ∀ v ∈ hubs i, graph.neighborFinset v = privates i ∪ terminals i
  privateNeighbors : ∀ i, ∀ v ∈ privates i, graph.neighborFinset v = hubs i
  terminalNeighbors : ∀ i, ∀ v ∈ terminals i, graph.neighborFinset v = hubs i ∪ ring v
  ringDegree : ∀ i, ∀ v ∈ terminals i, (ring v).card = 2
  ringTargets : ∀ i, ∀ v ∈ terminals i, ∀ w ∈ ring v, ∃ j, w ∈ terminals j
  wide : ∀ i, 3 ≤ ((terminals i).biUnion ring).card
  noDominator : ∀ i, ∀ v ∈ terminals i, ∃ w ∈ terminals i, w ≠ v ∧ v ∉ ring w

namespace Blocks

variable {graph : SimpleGraph V} [DecidableRel graph.Adj] {ι : Type*}
  (blocks : Blocks graph ι) {plus : Finset V}

def vertices (i : ι) : Finset V :=
  blocks.hubs i ∪ (blocks.privates i ∪ blocks.terminals i)

omit [Fintype V] in
private theorem split_union {left right : Finset V} (separate : Disjoint left right)
    (plus : Finset V) :
    ((left ∪ right) ∩ plus).card = (left ∩ plus).card + (right ∩ plus).card := by
  rw [Finset.union_inter_distrib_right]
  exact Finset.card_union_of_disjoint
    (separate.mono Finset.inter_subset_left Finset.inter_subset_left)

private theorem split_block (i : ι) (plus : Finset V) :
    (blocks.vertices i ∩ plus).card = (blocks.hubs i ∩ plus).card +
      ((blocks.privates i ∩ plus).card + (blocks.terminals i ∩ plus).card) := by
  rw [vertices, split_union (blocks.disjointSides i), split_union (blocks.disjointLeaves i)]

omit [Fintype V] in
private theorem exists_negative {part : Finset V} (few : (part ∩ plus).card < part.card) :
    ∃ v ∈ part, v ∉ plus := by
  obtain ⟨v, member, missing⟩ := Finset.exists_mem_notMem_of_card_lt_card few
  exact ⟨v, member, fun positive => missing (Finset.mem_inter.mpr ⟨member, positive⟩)⟩

private theorem negative_needs (legal : weaklyExternal graph plus) {v : V} (negative : v ∉ plus) :
    (graph.neighborFinset v).card / 2 ≤ (graph.neighborFinset v ∩ plus).card := by
  have bound := legal v
  rw [ite_eq_right negative, ← graph.card_neighborFinset_eq_degree,
    ← Finset.sdiff_eq_inter_compl] at bound
  have := Finset.card_sdiff_add_card_inter (graph.neighborFinset v) plus
  omega

private theorem negative_hub (legal : weaklyExternal graph plus) (i : ι)
    (missing : (blocks.hubs i ∩ plus).card < 2) :
    2 ≤ (blocks.privates i ∩ plus).card + (blocks.terminals i ∩ plus).card := by
  obtain ⟨v, member, negative⟩ := exists_negative (missing.trans_eq (blocks.cardHubs i).symm)
  have need := negative_needs legal negative
  rw [blocks.hubNeighbors i v member, Finset.card_union_of_disjoint (blocks.disjointLeaves i),
    blocks.cardPrivates i, split_union (blocks.disjointLeaves i)] at need
  have := blocks.cardTerminals i
  omega

private theorem both_negative (legal : weaklyExternal graph plus) (i : ι)
    (none : (blocks.hubs i ∩ plus).card = 0) : (blocks.privates i ∩ plus).card = 2 := by
  have forced : blocks.privates i ⊆ plus := by
    intro v member
    by_contra negative
    have need := negative_needs legal negative
    rw [blocks.privateNeighbors i v member, blocks.cardHubs i, none] at need
    omega
  rw [Finset.inter_eq_left.mpr forced, blocks.cardPrivates i]

private theorem both_positive (legal : weaklyExternal graph plus) (i : ι)
    (both : 2 ≤ (blocks.hubs i ∩ plus).card) : Disjoint (blocks.privates i) plus := by
  apply Finset.disjoint_left.mpr
  intro v member positive
  have bound := legal v
  rw [ite_eq_left positive, ← graph.card_neighborFinset_eq_degree,
    blocks.privateNeighbors i v member, blocks.cardHubs i] at bound
  omega

-- Mixed hubs require two more positives. With two negative hubs both
-- private vertices are positive, leaving no terminal in a minimal block.
private theorem basic_counts (legal : weaklyExternal graph plus) (i : ι) :
    2 ≤ (blocks.vertices i ∩ plus).card ∧
    ((blocks.vertices i ∩ plus).card = 2 →
      Disjoint (blocks.terminals i) plus ∧
        ((blocks.hubs i ∩ plus).card = 0 ∨ Disjoint (blocks.privates i) plus)) := by
  have split := blocks.split_block i plus
  have need := blocks.negative_hub legal i
  have forced := blocks.both_negative legal i
  simp only [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  omega

private theorem negative_terminal (legal : weaklyExternal graph plus) (i : ι)
    (v : V) (terminal : v ∈ blocks.terminals i) (negative : v ∉ plus) :
    2 ≤ (blocks.hubs i ∩ plus).card + (blocks.ring v ∩ plus).card := by
  have separate : Disjoint (blocks.hubs i) (blocks.ring v) := by
    apply Finset.disjoint_left.mpr
    intro w hub neighbor
    obtain ⟨j, target⟩ := blocks.ringTargets i v terminal w neighbor
    by_cases same : i = j
    · subst j
      exact Finset.disjoint_left.mp (blocks.disjointSides i) hub
        (Finset.mem_union_right _ target)
    · exact Finset.disjoint_left.mp (blocks.disjointBlocks i j same)
        (Finset.mem_union_left _ hub) (Finset.mem_union_right _ (Finset.mem_union_right _ target))
  have need := negative_needs legal negative
  rw [blocks.terminalNeighbors i v terminal, Finset.card_union_of_disjoint separate,
    blocks.cardHubs i, blocks.ringDegree i v terminal, split_union separate] at need
  exact need

-- If fewer than two hubs are positive, every negative terminal needs
-- a positive R-neighbour. A single positive terminal cannot dominate.
private theorem two_terminals (legal : weaklyExternal graph plus) (i : ι)
    (inside : ∀ v ∈ blocks.terminals i, blocks.ring v ∩ plus ⊆ blocks.terminals i ∩ plus)
    (missing : (blocks.hubs i ∩ plus).card < 2) :
    2 ≤ (blocks.terminals i ∩ plus).card := by
  have hit (v : V) (member : v ∈ blocks.terminals i) (negative : v ∉ plus) :
      ∃ w ∈ blocks.terminals i ∩ plus, w ∈ blocks.ring v := by
    have need := blocks.negative_terminal legal i v member negative
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (blocks.ring v ∩ plus).card by omega)
    exact ⟨w, inside v member hw, (Finset.mem_inter.mp hw).1⟩
  by_contra few
  have size := blocks.cardTerminals i
  obtain ⟨v, member, negative⟩ := exists_negative
    (show (blocks.terminals i ∩ plus).card < (blocks.terminals i).card by omega)
  obtain ⟨x, hx, _⟩ := hit v member negative
  have unique {w : V} (hw : w ∈ blocks.terminals i ∩ plus) : w = x :=
    Finset.card_le_one_iff.mp (by omega) hw hx
  obtain ⟨y, hy, different, missed⟩ := blocks.noDominator i x (Finset.mem_inter.mp hx).1
  have missedNegative : y ∉ plus :=
    fun positive => different (unique (Finset.mem_inter.mpr ⟨hy, positive⟩))
  obtain ⟨z, hz, neighbor⟩ := hit y hy missedNegative
  exact missed (unique hz ▸ neighbor)

private theorem exceptional_block (legal : weaklyExternal graph plus) (i : ι)
    (three : (blocks.vertices i ∩ plus).card = 3)
    (inside : ∀ v ∈ blocks.terminals i, blocks.ring v ∩ plus ⊆ blocks.terminals i ∩ plus) :
    Disjoint (blocks.privates i) plus ∧ (blocks.terminals i ∩ plus).card ≤ 2 := by
  have split := blocks.split_block i plus
  by_cases both : 2 ≤ (blocks.hubs i ∩ plus).card
  · exact ⟨blocks.both_positive legal i both, by omega⟩
  have many := blocks.two_terminals legal i inside (by omega)
  have forced := blocks.both_negative legal i
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  omega

variable [Fintype ι]

/-- Count any set of vertices by the blocks of the partition. -/
theorem sum_inter (plus : Finset V) :
    (∑ i, (blocks.vertices i ∩ plus).card) = plus.card := by
  have separate : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      (fun i => blocks.vertices i ∩ plus) := by
    intro i _ j _ different
    exact (blocks.disjointBlocks i j different).mono Finset.inter_subset_left Finset.inter_subset_left
  have cover : Finset.univ.biUnion blocks.vertices = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact blocks.cover v
  rw [← Finset.card_biUnion separate, ← Finset.biUnion_inter, cover, Finset.univ_inter]

private theorem one_extra (count : ι → ℕ) (lower : ∀ i, 2 ≤ count i)
    (total : ∑ i, count i = 2 * Fintype.card ι + 1) :
    ∃ special, count special = 3 ∧ ∀ i, i ≠ special → count i = 2 := by
  classical
  let extra := fun i => count i - 2
  have one : ∑ i, extra i = 1 := by
    unfold extra
    rw [Finset.sum_tsub_distrib _ (fun i _ => lower i), total, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
    omega
  obtain ⟨special, mem, nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, extra i ≠ 0 by omega)
  have split := Finset.add_sum_erase _ extra mem
  have unique : extra special = 1 := by omega
  refine ⟨special, ?_, fun i different => ?_⟩
  · unfold extra at unique
    omega
  · have rest := Finset.add_sum_erase _ extra (Finset.mem_erase.mpr ⟨different, Finset.mem_univ i⟩)
    have none : extra i = 0 := by omega
    unfold extra at none
    have := lower i
    omega

/-- Lemma 2. The argument works for any finite block index type, in
particular `Fin r` for every `r ≥ 2`. -/
theorem block_lemma (legal : weaklyExternal graph plus) :
    (∀ i, 2 ≤ (blocks.vertices i ∩ plus).card) ∧
    (plus.card = 2 * Fintype.card ι + 1 → ∀ i, Disjoint (blocks.privates i) plus) := by
  have lower (i : ι) := (blocks.basic_counts legal i).1
  refine ⟨lower, fun total => ?_⟩
  obtain ⟨special, three, others⟩ := one_extra (fun i => (blocks.vertices i ∩ plus).card)
    lower ((blocks.sum_inter plus).trans total)
  have ordinary (i : ι) (different : i ≠ special) :=
    (blocks.basic_counts legal i).2 (others i different)
  -- All positive terminal neighbours are in the exceptional block.
  have inside (i : ι) (v : V) (member : v ∈ blocks.terminals i) :
      blocks.ring v ∩ plus ⊆ blocks.terminals special ∩ plus := by
    intro w hw
    obtain ⟨neighbor, positive⟩ := Finset.mem_inter.mp hw
    obtain ⟨j, target⟩ := blocks.ringTargets i v member w neighbor
    by_cases same : j = special
    · exact Finset.mem_inter.mpr ⟨same ▸ target, positive⟩
    · exact False.elim (Finset.disjoint_left.mp (ordinary j same).1 target positive)
  obtain ⟨safe, bound⟩ := blocks.exceptional_block legal special three (inside special)
  intro i
  by_cases same : i = special
  · exact same ▸ safe
  obtain ⟨noTerminals, emptyHubs | noPrivates⟩ := ordinary i same
  · -- All R-neighbours of this block would need to be positive.
    have all : (blocks.terminals i).biUnion blocks.ring ⊆ blocks.terminals special ∩ plus := by
      apply Finset.biUnion_subset.mpr
      intro v member
      have need := blocks.negative_terminal legal i v member
        (Finset.disjoint_left.mp noTerminals member)
      have degree := blocks.ringDegree i v member
      have full : blocks.ring v ∩ plus = blocks.ring v :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact full ▸ inside i v member
    have := (blocks.wide i).trans (Finset.card_le_card all)
    omega
  · exact noPrivates

/-- The gap at the middle of the two block-flip witnesses, for any
region containing the hubs and terminals. -/
theorem forbidden (region : Finset V)
    (contains : ∀ i, blocks.hubs i ∪ blocks.terminals i ⊆ region) :
    ¬ attainable (weaklyExternal graph) region (2 * Fintype.card ι) (2 * Fintype.card ι + 1) := by
  rintro ⟨plus, legal, size, fits⟩
  have negative := (blocks.block_lemma legal).2 size
  have covered : plus ⊆ region := by
    intro v positive
    obtain ⟨i, member⟩ := blocks.cover v
    apply contains i
    simp only [Finset.mem_union] at member ⊢
    rcases member with hub | priv | terminal
    · exact Or.inl hub
    · exact False.elim (Finset.disjoint_left.mp (negative i) priv positive)
    · exact Or.inr terminal
  rw [Finset.inter_eq_right.mpr covered] at fits
  omega

#print axioms block_lemma
#print axioms forbidden

end Blocks

end Sidep.Quota
