module

public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
For a complement-closed family of subsets, test all one-sided quotas by
testing just the empty region and strict minorities on odd regions.
The parameter is the size of the positive class; the charge is twice
that size minus the number of vertices.
-/

@[expose] public section

namespace Sidep.Quota

variable {V : Type*} [DecidableEq V]

def attainable (family : Finset V → Prop) (region : Finset V) (budget size : ℕ) : Prop :=
  ∃ plus, family plus ∧ plus.card = size ∧ (region ∩ plus).card ≤ budget

def interval (spectrum : ℕ → Prop) : Prop :=
  (∃ size, spectrum size) ∧
    ∀ left right middle, spectrum left → spectrum right →
      left ≤ middle → middle ≤ right → spectrum middle

def allQuotas (family : Finset V → Prop) : Prop :=
  ∀ region budget, region.card / 2 ≤ budget →
    interval (attainable family region budget)

theorem shrink {region plus : Finset V} {budget : ℕ}
    (eligible : region.card / 2 ≤ budget) (active : budget < region.card)
    (fits : (region ∩ plus).card ≤ budget) :
    ∃ small : Finset V, small ⊆ region ∧ Odd small.card ∧
      (small ∩ plus).card ≤ small.card / 2 ∧
      ∀ other, (small ∩ other).card ≤ small.card / 2 →
        (region ∩ other).card ≤ budget := by
  let required := region.card - budget
  have enough : required ≤ (region \ plus).card := by
    have := Finset.card_sdiff_add_card_inter region plus
    unfold required
    omega
  obtain ⟨witness, inside, count⟩ := Finset.exists_subset_card_eq enough
  have lower : witness.card ≤ 2 * required - 1 := by
    unfold required at *
    omega
  have upper : 2 * required - 1 ≤ region.card := by
    unfold required
    omega
  obtain ⟨small, contains, subset, size⟩ :=
    Finset.exists_subsuperset_card_eq (inside.trans Finset.sdiff_subset) lower upper
  have kept : witness ⊆ small \ plus := by
    intro vertex member
    exact Finset.mem_sdiff.mpr ⟨contains member, (Finset.mem_sdiff.mp (inside member)).2⟩
  refine ⟨small, subset, Nat.odd_iff.mpr ?_, ?_, ?_⟩
  · unfold required at *
    omega
  · have := Finset.card_le_card kept
    have split := Finset.card_sdiff_add_card_inter small plus
    omega
  · intro other fitsSmall
    have := Finset.card_le_card (Finset.sdiff_subset_sdiff_left other subset)
    have splitSmall := Finset.card_sdiff_add_card_inter small other
    have splitLarge := Finset.card_sdiff_add_card_inter region other
    unfold required at *
    omega

variable [Fintype V] {family : Finset V → Prop}

private theorem one_orientation (closed : ∀ plus, family plus → family plusᶜ)
    {region : Finset V} {budget : ℕ} (eligible : region.card / 2 ≤ budget)
    {plus : Finset V} (legal : family plus) :
    attainable family region budget plus.card ∨
      attainable family region budget plusᶜ.card := by
  by_cases fits : (region ∩ plus).card ≤ budget
  · exact Or.inl ⟨plus, legal, rfl, fits⟩
  · refine Or.inr ⟨plusᶜ, closed plus legal, rfl, ?_⟩
    rw [← Finset.sdiff_eq_inter_compl]
    have := Finset.card_sdiff_add_card_inter region plus
    omega

theorem odd_region_reduction (closed : ∀ plus, family plus → family plusᶜ) :
    allQuotas family ↔
      interval (attainable family ∅ 0) ∧
      ∀ region : Finset V, Odd region.card →
        interval (attainable family region (region.card / 2)) := by
  constructor
  · intro all
    exact ⟨all ∅ 0 (by simp), fun region _ => all region _ le_rfl⟩
  rintro ⟨full, restricted⟩ region budget eligible
  constructor
  · obtain ⟨_, plus, legal, _⟩ := full.1
    rcases one_orientation closed eligible legal with direct | reversed
    · exact ⟨_, direct⟩
    · exact ⟨_, reversed⟩
  rintro left right middle ⟨low, lowLegal, lowSize, lowFits⟩
    ⟨high, highLegal, highSize, highFits⟩ lower upper
  obtain ⟨target, targetLegal, targetSize, _⟩ := full.2 left right middle
    ⟨low, lowLegal, lowSize, by simp⟩ ⟨high, highLegal, highSize, by simp⟩ lower upper
  by_cases active : budget < region.card
  · have mirror := Finset.card_compl_add_card target
    -- Keep the endpoint on the same side of the centre as the missing size.
    by_cases firstHalf : 2 * middle ≤ Fintype.card V
    · obtain ⟨small, _, odd, kept, lift⟩ := shrink eligible active lowFits
      have hits : attainable family small (small.card / 2) middle := by
        rcases one_orientation (region := small) closed le_rfl targetLegal with direct | reversed
        · exact targetSize ▸ direct
        · exact (restricted small odd).2 left targetᶜ.card middle
            ⟨low, lowLegal, lowSize, kept⟩ reversed lower (by omega)
      obtain ⟨plus, legal, size, fits⟩ := hits
      exact ⟨plus, legal, size, lift plus fits⟩
    · obtain ⟨small, _, odd, kept, lift⟩ := shrink eligible active highFits
      have hits : attainable family small (small.card / 2) middle := by
        rcases one_orientation (region := small) closed le_rfl targetLegal with direct | reversed
        · exact targetSize ▸ direct
        · exact (restricted small odd).2 targetᶜ.card right middle
            reversed ⟨high, highLegal, highSize, kept⟩ (by omega) upper
      obtain ⟨plus, legal, size, fits⟩ := hits
      exact ⟨plus, legal, size, lift plus fits⟩
  · exact ⟨target, targetLegal, targetSize,
      (Finset.card_le_card Finset.inter_subset_left).trans (by omega)⟩

def weaklyExternal (graph : SimpleGraph V) [DecidableRel graph.Adj] (plus : Finset V) : Prop :=
  ∀ vertex, ((graph.neighborFinset vertex) ∩
    (if vertex ∈ plus then plus else plusᶜ)).card ≤ (graph.degree vertex + 1) / 2

theorem graph_reduction (graph : SimpleGraph V) [DecidableRel graph.Adj] :
    allQuotas (weaklyExternal graph) ↔
      interval (attainable (weaklyExternal graph) ∅ 0) ∧
      ∀ region : Finset V, Odd region.card →
        interval (attainable (weaklyExternal graph) region (region.card / 2)) := by
  apply odd_region_reduction
  intro plus legal vertex
  by_cases member : vertex ∈ plus <;> simpa [member] using legal vertex

#print axioms graph_reduction

namespace Witness

abbrev Vertex := Fin 13

/-- Two complete bipartite blocks with the cycle 4,6,5,7,8,4. -/
def row (vertex : Vertex) : Finset Vertex :=
  match vertex.val with
  | 0 | 1 => {4, 5, 9, 10}
  | 2 | 3 => {6, 7, 8, 11, 12}
  | 4 => {0, 1, 6, 8}
  | 5 => {0, 1, 6, 7}
  | 6 => {2, 3, 4, 5}
  | 7 => {2, 3, 5, 8}
  | 8 => {2, 3, 4, 7}
  | 9 | 10 => {0, 1}
  | _ => {2, 3}

def graph : SimpleGraph Vertex where
  Adj vertex other := other ∈ row vertex
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel graph.Adj :=
  fun vertex other => inferInstanceAs (Decidable (other ∈ row vertex))

def region : Finset Vertex := {0, 1, 2, 3, 4, 5, 6, 7, 8}

theorem neighbors (vertex : Vertex) : graph.neighborFinset vertex = row vertex := by
  ext other
  exact graph.mem_neighborFinset vertex other

theorem degreeBound : ∀ vertex, graph.degree vertex ≤ 5 := by
  simp_rw [← graph.card_neighborFinset_eq_degree, neighbors]
  decide +kernel

theorem four : attainable (weaklyExternal graph) region 4 4 := by
  refine ⟨{0, 1, 2, 3}, ?_, by decide, by decide⟩
  unfold weaklyExternal
  simp_rw [← graph.card_neighborFinset_eq_degree, neighbors]
  decide +kernel

theorem six : attainable (weaklyExternal graph) region 4 6 := by
  refine ⟨{2, 3, 4, 5, 9, 10}, ?_, by decide, by decide⟩
  unfold weaklyExternal
  simp_rw [← graph.card_neighborFinset_eq_degree, neighbors]
  decide +kernel

def bit (plus : Finset Vertex) (vertex : Vertex) : Fin 2 :=
  if vertex ∈ plus then 1 else 0

theorem count (plus vertices : Finset Vertex) :
    (vertices ∩ plus).card = ∑ i ∈ vertices, (bit plus i).val := by
  rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro vertex _
  by_cases member : vertex ∈ plus <;> simp [bit, member]

/-- For h = floor(degree/2), the number of positive neighbours plus
h times the vertex's own bit lies between h and the degree. -/
theorem constraint {plus : Finset Vertex} (legal : weaklyExternal graph plus) (i : Vertex) :
    let half := (row i).card / 2
    let score := (row i ∩ plus).card + half * (bit plus i).val
    half ≤ score ∧ score ≤ (row i).card := by
  have rule := legal i
  rw [← graph.card_neighborFinset_eq_degree, neighbors] at rule
  have split := Finset.card_sdiff_add_card_inter (row i) plus
  rw [Finset.sdiff_eq_inter_compl] at split
  by_cases member : i ∈ plus <;> simp [bit, member] at rule ⊢ <;> omega

-- Finite arithmetic, checked by reduction in Lean's kernel. First reject
-- the wrong size or quota; then even the necessary inequalities suffice.
set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem incompatible :
    ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Fin 2),
    b0.val + b1.val + b2.val + b3.val + b4.val + b5.val + b6.val + b7.val +
      b8.val + b9.val + b10.val + b11.val + b12.val = 5 →
    b0.val + b1.val + b2.val + b3.val + b4.val + b5.val + b6.val + b7.val + b8.val ≤ 4 →
    2 ≤ b4.val + b5.val + b9.val + b10.val + 2*b0.val →
    2 ≤ b4.val + b5.val + b9.val + b10.val + 2*b1.val →
    2 ≤ b6.val + b7.val + b8.val + b11.val + b12.val + 2*b2.val →
    2 ≤ b6.val + b7.val + b8.val + b11.val + b12.val + 2*b3.val →
    1 ≤ b0.val + b1.val + b9.val → b0.val + b1.val + b9.val ≤ 2 →
    1 ≤ b0.val + b1.val + b10.val → b0.val + b1.val + b10.val ≤ 2 →
    1 ≤ b2.val + b3.val + b11.val → b2.val + b3.val + b11.val ≤ 2 →
    1 ≤ b2.val + b3.val + b12.val → b2.val + b3.val + b12.val ≤ 2 →
    2 ≤ b0.val + b1.val + b6.val + b8.val + 2*b4.val →
    2 ≤ b0.val + b1.val + b6.val + b7.val + 2*b5.val →
    2 ≤ b2.val + b3.val + b4.val + b5.val + 2*b6.val →
    2 ≤ b2.val + b3.val + b5.val + b8.val + 2*b7.val →
    2 ≤ b2.val + b3.val + b4.val + b7.val + 2*b8.val → False := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem not_five : ¬ attainable (weaklyExternal graph) region 4 5 := by
  rintro ⟨plus, legal, size, quota⟩
  have allVertices : (Finset.univ : Finset Vertex) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  rw [← Finset.univ_inter plus, allVertices] at size
  have h0 := constraint legal 0
  have h1 := constraint legal 1
  have h2 := constraint legal 2
  have h3 := constraint legal 3
  have h4 := constraint legal 4
  have h5 := constraint legal 5
  have h6 := constraint legal 6
  have h7 := constraint legal 7
  have h8 := constraint legal 8
  have h9 := constraint legal 9
  have h10 := constraint legal 10
  have h11 := constraint legal 11
  have h12 := constraint legal 12
  simp (disch := decide) only [region, row, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    count, Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem,
    Finset.card_singleton, Nat.reduceAdd, Nat.reduceDiv, one_mul, ← Nat.add_assoc]
    at size quota h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact incompatible (bit plus 0) (bit plus 1) (bit plus 2) (bit plus 3) (bit plus 4)
    (bit plus 5) (bit plus 6) (bit plus 7) (bit plus 8) (bit plus 9) (bit plus 10)
    (bit plus 11) (bit plus 12) size quota h0.1 h1.1 h2.1 h3.1
    h9.1 h9.2 h10.1 h10.2 h11.1 h11.2 h12.1 h12.2 h4.1 h5.1 h6.1 h7.1 h8.1

theorem counterexample :
    (∀ vertex, graph.degree vertex ≤ 5) ∧ region.card = 9 ∧
    region.card / 2 ≤ 4 ∧ ¬ interval (attainable (weaklyExternal graph) region 4) := by
  refine ⟨degreeBound, by decide, by decide, ?_⟩
  intro assumption
  exact not_five (assumption.2 4 6 5 four six (by decide) (by decide))

theorem refute_universal :
    ¬ (∀ (candidate : SimpleGraph Vertex) [DecidableRel candidate.Adj],
       (∀ vertex, candidate.degree vertex ≤ 5) → allQuotas (weaklyExternal candidate)) := by
  intro universal
  exact counterexample.2.2.2 (universal graph degreeBound region 4 (by decide))

#print axioms four
#print axioms six
#print axioms not_five
#print axioms counterexample
#print axioms refute_universal

end Witness

end Sidep.Quota
