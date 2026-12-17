module

public import Quota

/-!
Table 1 of *Weakly external colourings with a vertex-set quota*.
Each legal subset contributes one pair (size, positives in the region).
The list of pairs keeps multiplicities, so the same enumeration gives
both columns of counts and the minimum spend before the quota.
-/

@[expose] public section

namespace Sidep.Quota.Witness

private abbrev Bits :=
  Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 ×
  Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2

private def encode (plus : Finset Vertex) : Bits :=
  (bit plus 0, bit plus 1, bit plus 2, bit plus 3, bit plus 4, bit plus 5, bit plus 6,
   bit plus 7, bit plus 8, bit plus 9, bit plus 10, bit plus 11, bit plus 12)

private theorem all_vertices : (Finset.univ : Finset Vertex) =
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide

private theorem all_rows (test : Vertex → Prop) :
    (∀ v, test v) ↔ test 0 ∧ test 1 ∧ test 2 ∧ test 3 ∧ test 4 ∧ test 5 ∧ test 6 ∧
      test 7 ∧ test 8 ∧ test 9 ∧ test 10 ∧ test 11 ∧ test 12 := by
  have full : (∀ v, test v) ↔ ∀ v ∈ (Finset.univ : Finset Vertex), test v := by simp
  rw [full, all_vertices]
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]

-- Equality of the thirteen coordinates determines every membership decision.
-- The two finite types have the same cardinality, so this also proves coverage.
private theorem encode_bijective : Function.Bijective encode := by
  apply (Fintype.bijective_iff_injective_and_card encode).mpr
  constructor
  · intro left right same
    have agree : ∀ v, bit left v = bit right v := by
      rw [all_rows]
      simpa only [encode, Prod.mk.injEq] using same
    ext v
    have := agree v
    by_cases h : v ∈ left <;> by_cases k : v ∈ right <;> simp [bit, h, k] at *
  · simp only [Bits, Vertex, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin]
    decide

private def fits (degree : ℕ) (own : Fin 2) (positiveNeighbors : ℕ) : Bool :=
  let half := degree / 2
  let score := positiveNeighbors + half * own.val
  decide (half ≤ score ∧ score ≤ degree)

private theorem fits_iff (plus : Finset Vertex) :
    weaklyExternal graph plus ↔
      ∀ v, fits (row v).card (bit plus v) (row v ∩ plus).card = true := by
  simp only [fits, decide_eq_true_eq]
  constructor
  · exact fun legal v => constraint legal v
  · intro tests v
    rw [← graph.card_neighborFinset_eq_degree, neighbors]
    have test := tests v
    have split := Finset.card_sdiff_add_card_inter (row v) plus
    rw [Finset.sdiff_eq_inter_compl] at split
    by_cases member : v ∈ plus <;> simp [bit, member] at test ⊢ <;> omega

private def valid : Bits → Bool
  | (b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12) =>
    fits 4 b0 (b4.val + b5.val + b9.val + b10.val) &&
    fits 4 b1 (b4.val + b5.val + b9.val + b10.val) &&
    fits 5 b2 (b6.val + b7.val + b8.val + b11.val + b12.val) &&
    fits 5 b3 (b6.val + b7.val + b8.val + b11.val + b12.val) &&
    fits 4 b4 (b0.val + b1.val + b6.val + b8.val) &&
    fits 4 b5 (b0.val + b1.val + b6.val + b7.val) &&
    fits 4 b6 (b2.val + b3.val + b4.val + b5.val) &&
    fits 4 b7 (b2.val + b3.val + b5.val + b8.val) &&
    fits 4 b8 (b2.val + b3.val + b4.val + b7.val) &&
    fits 2 b9 (b0.val + b1.val) &&
    fits 2 b10 (b0.val + b1.val) &&
    fits 2 b11 (b2.val + b3.val) &&
    fits 2 b12 (b2.val + b3.val)

set_option maxHeartbeats 1000000 in
private theorem valid_iff (plus : Finset Vertex) :
    valid (encode plus) = true ↔ weaklyExternal graph plus := by
  rw [fits_iff, all_rows]
  simp (disch := decide) only [encode, valid, Bool.and_eq_true, and_assoc,
    row, Fin.coe_ofNat_eq_mod, Nat.reduceMod, count, Finset.sum_insert,
    Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton,
    Nat.reduceAdd, ← Nat.add_assoc]

private abbrev Entry := ℕ × ℕ

private def entry : Bits → Entry
  | (b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12) =>
    let spent := b0.val + b1.val + b2.val + b3.val + b4.val +
      b5.val + b6.val + b7.val + b8.val
    (spent + b9.val + b10.val + b11.val + b12.val, spent)

private theorem entry_encode (plus : Finset Vertex) :
    entry (encode plus) = (plus.card, (region ∩ plus).card) := by
  have size : plus.card = ((Finset.univ : Finset Vertex) ∩ plus).card := by simp
  rw [size, all_vertices]
  simp (disch := decide) only [entry, encode, region, count, Finset.sum_insert,
    Finset.sum_singleton, ← Nat.add_assoc]

private def emit (assignment : Bits) : List Entry :=
  if valid assignment then [entry assignment] else []

-- Keep every entry from both branches, including repeats.
private def branch (f : Fin 2 → List Entry) : List Entry :=
  f 0 ++ f 1

private def byHubs (b0 b1 : Fin 2) : List Entry :=
  branch fun b2 => branch fun b3 =>
  branch fun b4 => branch fun b5 => branch fun b6 => branch fun b7 =>
  branch fun b8 => branch fun b9 => branch fun b10 => branch fun b11 =>
  branch fun b12 => emit (b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12)

private def census : List Entry :=
  branch fun b0 => branch fun b1 => byHubs b0 b1

private theorem count_branch (test : Entry → Bool) (f : Fin 2 → List Entry) :
    (branch f).countP test = ∑ b, (f b).countP test := by
  rw [branch, List.countP_append,
    show (Finset.univ : Finset (Fin 2)) = {0, 1} from by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem count_census (test : Entry → Bool) :
    census.countP test = ∑ assignment : Bits, (emit assignment).countP test := by
  unfold census byHubs
  iterate 12
    rw [count_branch, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro _ _
  exact count_branch _ _

/-- Multiplicities of (positive class size, positives in the region).
`histogram_spec` checks these against all subsets of the actual graph. -/
def histogram : List (ℕ × ℕ) :=
  List.replicate 1 (4, 4) ++ List.replicate 11 (5, 5) ++
  List.replicate 57 (6, 4) ++ List.replicate 56 (6, 5) ++ List.replicate 7 (6, 6) ++
  List.replicate 7 (7, 3) ++ List.replicate 56 (7, 4) ++ List.replicate 57 (7, 5) ++
  List.replicate 11 (8, 4) ++ List.replicate 1 (9, 5)

-- Split the kernel reductions into four independent groups of 2^11 cases.
-- Both orders of mixed signs are checked; no symmetry is assumed.
private def neitherHub : List Entry :=
  List.replicate 7 (6, 4) ++ List.replicate 7 (7, 3) ++ List.replicate 16 (7, 4) ++
  List.replicate 9 (8, 4) ++ List.replicate 1 (9, 5)

private def oneHub : List Entry :=
  List.replicate 1 (5, 5) ++ List.replicate 25 (6, 4) ++ List.replicate 20 (6, 5) ++
  List.replicate 20 (7, 4) ++ List.replicate 25 (7, 5) ++ List.replicate 1 (8, 4)

private def bothHubs : List Entry :=
  List.replicate 1 (4, 4) ++ List.replicate 9 (5, 5) ++ List.replicate 16 (6, 5) ++
  List.replicate 7 (6, 6) ++ List.replicate 7 (7, 5)

section

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

private theorem check00 : (byHubs 0 0).Perm neitherHub := by decide +kernel
private theorem check01 : (byHubs 0 1).Perm oneHub := by decide +kernel
private theorem check10 : (byHubs 1 0).Perm oneHub := by decide +kernel
private theorem check11 : (byHubs 1 1).Perm bothHubs := by decide +kernel

private theorem census_perm_histogram : census.Perm histogram := by
  have combine : ((neitherHub ++ oneHub) ++ (oneHub ++ bothHubs)).Perm histogram := by
    decide +kernel
  exact ((check00.append check01).append (check10.append check11)).trans combine

end

local instance (plus : Finset Vertex) : Decidable (weaklyExternal graph plus) := by
  unfold weaklyExternal
  infer_instance

/-- Counts agree for every test on the two statistics. In particular this
checks zero counts as well as the entries displayed in `histogram`. -/
theorem histogram_spec (test : ℕ × ℕ → Bool) :
    (Finset.univ.filter fun plus : Finset Vertex =>
      weaklyExternal graph plus ∧ test (plus.card, (region ∩ plus).card) = true).card =
      histogram.countP test := by
  rw [Finset.card_filter, ← census_perm_histogram.countP_eq test, count_census]
  refine Fintype.sum_bijective encode encode_bijective _ _ ?_
  intro plus
  by_cases legal : weaklyExternal graph plus <;>
    simp [emit, valid_iff, entry_encode, legal]

theorem total_counts :
    (Finset.univ : Finset (Finset Vertex)).card = 8192 ∧
    (Finset.univ.filter fun plus : Finset Vertex => weaklyExternal graph plus).card = 264 ∧
    (Finset.univ.filter fun plus : Finset Vertex =>
      weaklyExternal graph plus ∧ (region ∩ plus).card ≤ 4).card = 132 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    decide
  · have total : histogram.countP (fun _ => true) = 264 := by decide +kernel
    simpa only [and_true] using (histogram_spec (fun _ => true)).trans total
  · have total : histogram.countP (fun e => decide (e.2 ≤ 4)) = 132 := by decide +kernel
    simpa only [decide_eq_true_eq] using (histogram_spec (fun e => decide (e.2 ≤ 4))).trans total

/-- Unrestricted colourings with exactly `size` positives. -/
def legalSets (size : ℕ) : Finset (Finset Vertex) :=
  Finset.univ.filter fun plus => weaklyExternal graph plus ∧ plus.card = size

/-- The same colourings after imposing the indicated budget on `region`. -/
def quotaSets (budget size : ℕ) : Finset (Finset Vertex) :=
  (legalSets size).filter fun plus => (region ∩ plus).card ≤ budget

theorem card_legalSets (size : ℕ) :
    (legalSets size).card = histogram.countP (fun e => decide (e.1 = size)) := by
  simpa only [legalSets, decide_eq_true_eq] using
    histogram_spec (fun e => decide (e.1 = size))

theorem card_quotaSets (budget size : ℕ) :
    (quotaSets budget size).card =
      histogram.countP (fun e => decide (e.1 = size ∧ e.2 ≤ budget)) := by
  simpa only [quotaSets, legalSets, Finset.filter_filter, and_assoc, decide_eq_true_eq] using
    histogram_spec (fun e => decide (e.1 = size ∧ e.2 ≤ budget))

theorem attainable_iff_card (budget size : ℕ) :
    attainable (weaklyExternal graph) region budget size ↔ 0 < (quotaSets budget size).card := by
  simp [attainable, quotaSets, legalSets, Finset.card_pos, Finset.Nonempty, and_assoc]

/-- The minimum belongs to the set of unrestricted spends and is a lower
bound on that set, even when no colouring in the row fits budget four. -/
def tableRow (size unrestricted restricted minimum : ℕ) : Prop :=
  (legalSets size).card = unrestricted ∧
  (quotaSets 4 size).card = restricted ∧
  IsLeast {spent | ∃ plus ∈ legalSets size, (region ∩ plus).card = spent} minimum

private theorem row_of_counts {size unrestricted restricted minimum : ℕ}
    (counts :
      histogram.countP (fun e => decide (e.1 = size)) = unrestricted ∧
      histogram.countP (fun e => decide (e.1 = size ∧ e.2 ≤ 4)) = restricted ∧
      0 < histogram.countP (fun e => decide (e.1 = size ∧ e.2 ≤ minimum)) ∧
      histogram.countP (fun e => decide (e.1 = size ∧ e.2 ≤ minimum - 1)) = 0) :
    tableRow size unrestricted restricted minimum := by
  rw [← card_legalSets, ← card_quotaSets, ← card_quotaSets, ← card_quotaSets] at counts
  obtain ⟨total, allowed, meets, below⟩ := counts
  have lower : ∀ plus ∈ legalSets size, minimum ≤ (region ∩ plus).card := by
    intro plus member
    by_contra small
    have hit : plus ∈ quotaSets (minimum - 1) size := Finset.mem_filter.mpr ⟨member, by omega⟩
    have positive := Finset.card_pos.mpr ⟨plus, hit⟩
    omega
  obtain ⟨plus, member⟩ := Finset.card_pos.mp meets
  obtain ⟨legal, bound⟩ := Finset.mem_filter.mp member
  refine ⟨total, allowed, ⟨plus, legal, le_antisymm bound (lower plus legal)⟩, ?_⟩
  rintro _ ⟨other, otherLegal, rfl⟩
  exact lower other otherLegal

theorem excluded_sizes (size : ℕ) (outside : size < 4 ∨ 9 < size) :
    (legalSets size).card = 0 ∧ ∀ budget, (quotaSets budget size).card = 0 := by
  have range : ∀ e ∈ histogram, 4 ≤ e.1 ∧ e.1 ≤ 9 := by decide +kernel
  have empty : (legalSets size).card = 0 := by
    rw [card_legalSets, List.countP_eq_zero]
    intro e member
    simp only [decide_eq_true_eq]
    have := range e member
    omega
  refine ⟨empty, fun budget => ?_⟩
  simp [quotaSets, Finset.card_eq_zero.mp empty]

/-- All six rows of Table 1. `excluded_sizes` also rules out any omitted size. -/
theorem table1 :
    tableRow 4 1 1 4 ∧ tableRow 5 11 0 5 ∧ tableRow 6 120 57 4 ∧
    tableRow 7 120 63 3 ∧ tableRow 8 11 11 4 ∧ tableRow 9 1 0 5 ∧
    ∀ size, size < 4 ∨ 9 < size →
      (legalSets size).card = 0 ∧ ∀ budget, (quotaSets budget size).card = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, excluded_sizes⟩
  all_goals
    apply row_of_counts
    decide +kernel

theorem unrestricted_sizes (size : ℕ) :
    attainable (weaklyExternal graph) ∅ 0 size ↔ 4 ≤ size ∧ size ≤ 9 := by
  have positive : attainable (weaklyExternal graph) ∅ 0 size ↔ 0 < (legalSets size).card := by
    simp [attainable, legalSets, Finset.card_pos, Finset.Nonempty]
  rw [positive, card_legalSets, List.countP_pos_iff]
  simp only [histogram, List.mem_append, List.mem_replicate]
  simp [or_and_right, exists_or]
  omega

theorem sizes_by_budget (budget size : ℕ) :
    attainable (weaklyExternal graph) region budget size ↔
      (size = 4 ∧ 4 ≤ budget) ∨ (size = 5 ∧ 5 ≤ budget) ∨ (size = 6 ∧ 4 ≤ budget) ∨
      (size = 7 ∧ 3 ≤ budget) ∨ (size = 8 ∧ 4 ≤ budget) ∨ (size = 9 ∧ 5 ≤ budget) := by
  rw [attainable_iff_card, card_quotaSets, List.countP_pos_iff]
  simp only [histogram, List.mem_append, List.mem_replicate]
  simp [or_and_right, exists_or]
  omega

theorem restricted_sizes (size : ℕ) :
    attainable (weaklyExternal graph) region 4 size ↔ size ∈ ({4, 6, 7, 8} : Finset ℕ) := by
  simp [sizes_by_budget]

theorem restricted_charges (charge : ℤ) :
    (∃ size, attainable (weaklyExternal graph) region 4 size ∧
      charge = 2 * (size : ℤ) - Fintype.card Vertex) ↔
    charge ∈ ({-5, -1, 1, 3} : Finset ℤ) := by
  simp [restricted_sizes, Vertex, or_and_right, exists_or]

#print axioms histogram_spec
#print axioms total_counts
#print axioms table1
#print axioms unrestricted_sizes
#print axioms sizes_by_budget
#print axioms restricted_sizes
#print axioms restricted_charges

end Sidep.Quota.Witness
