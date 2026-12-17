module

public import Quota.Minimum.Labels
public import Quota.Minimum.Replay

/-!
# Interpreting a crossing matrix as part of a real cut

Label the whole vertex set, including isolates, with the first interval
of positions for the larger class. Crossing edges are read off the
packed matrix in either direction. The remaining rows are *the actual
internal neighbours* of the graph, not arbitrary choices by the checker.
-/

@[expose] public section

namespace Sidep.Quota.Minimum

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {a b n : ℕ} {f : ℕ → V}

def encode (n : ℕ) (f : ℕ → V) (S : Finset V) :=
  word n (fun i => decide (f i ∈ S))

def decode (n : ℕ) (f : ℕ → V) (z : ℕ) :=
  ((Finset.range n).filter fun i => z.testBit i).image f

omit [Fintype V] in
theorem encode_bit {i : ℕ} (hi : i < n) (S : Finset V) :
    (encode n f S).testBit i = true ↔ f i ∈ S := by
  simp [encode, word_bit, hi]

theorem Labels.decode_bit (lab : Labels Finset.univ n f) {i : ℕ} (hi : i < n) (z : ℕ) :
    z.testBit i = true ↔ f i ∈ decode n f z := by
  constructor
  · intro truth
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, truth⟩, rfl⟩
  · intro member
    obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp member
    obtain ⟨range, truth⟩ := Finset.mem_filter.mp hj
    exact lab.inj range (Finset.mem_range.mpr hi) eq ▸ truth

theorem Labels.measure_all (lab : Labels Finset.univ n f) {z : ℕ} {S : Finset V}
    (bits : ∀ i < n, z.testBit i = true ↔ f i ∈ S) : weight n z = S.card := by
  simpa using lab.measure z S bits

theorem Labels.measure_both (lab : Labels Finset.univ n f) {x y : ℕ} {S T : Finset V}
    (first : ∀ i < n, x.testBit i = true ↔ f i ∈ S)
    (second : ∀ i < n, y.testBit i = true ↔ f i ∈ T) :
    weight n (x &&& y) = (S ∩ T).card := by
  apply lab.measure_all
  intro i hi
  rw [Nat.testBit_and, Bool.and_eq_true, first i hi, second i hi, Finset.mem_inter]

def own (A : Finset V) (v : V) := if v ∈ A then A else Aᶜ

theorem own_iff {x v : V} {A : Finset V} :
    x ∈ own A v ↔ (x ∈ A ↔ v ∈ A) := by
  by_cases member : v ∈ A <;> simp [own, member]

structure Layout (V : Type*) [Fintype V] [DecidableEq V] (a b : ℕ) where
  A : Finset V
  left : ℕ → V
  right : ℕ → V
  first : Labels A a left
  last : Labels Aᶜ b right

namespace Layout

variable (L : Layout V a b)

def vertex := glue a L.left L.right

theorem labels : Labels Finset.univ (a+b) L.vertex := glue_labels L.first L.last

theorem side {i : ℕ} (hi : i < a+b) : L.vertex i ∈ L.A ↔ i < a :=
  glue_side L.first L.last hi

theorem small_bit (i : ℕ) (hi : i < a+b) :
    (sideB a b).testBit i = true ↔ L.vertex i ∈ L.Aᶜ := by
  simp [sideB, Nat.testBit_xor, full_bit, hi, L.side hi]

theorem opposite_bit (target : ℕ) {i : ℕ} (hi : i < a+b) (j : ℕ) (hj : j < a+b) :
    (opposite (a+b) target i).testBit j = true ↔
      L.vertex j ∈ (own (decode (a+b) L.vertex target) (L.vertex i))ᶜ := by
  rw [Finset.mem_compl, own_iff, ← L.labels.decode_bit hi, ← L.labels.decode_bit hj]
  cases hv : target.testBit i <;>
    simp [opposite, hv, Nat.testBit_xor, full_bit, hj]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def matrix := pack a (incidence G a L.left L.right) b

def interior (i : ℕ) :=
  encode (a+b) L.vertex (G.neighborFinset (L.vertex i) ∩ own L.A (L.vertex i))

theorem interior_bit (i j : ℕ) (hj : j < a+b) :
    (L.interior G i).testBit j = true ↔
    L.vertex j ∈ G.neighborFinset (L.vertex i) ∩ own L.A (L.vertex i) :=
  encode_bit hj _

theorem crossing_bit {i : ℕ} (hi : i < a+b) (j : ℕ) (hj : j < a+b) :
    (crossing a b (L.matrix G) i).testBit j = true ↔
    L.vertex j ∈ G.neighborFinset (L.vertex i) ∩ (own L.A (L.vertex i))ᶜ := by
  let rows := incidence G a L.left L.right
  have valid : ∀ k < b, rows k < 2^a := fun _ _ => word_lt _ _
  rw [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_compl, own_iff, L.side hi, L.side hj]
  change (crossing a b (pack a rows b) i).testBit j = true ↔ _
  by_cases ia : i < a
  · rw [crossing, ite_eq_left ia, Nat.testBit_shiftLeft]
    by_cases ja : j < a
    · simp [ia, ja, show ¬ j ≥ a by omega]
    · rw [column_bit valid i _ (show j-a < b by omega)]
      simp [rows, incidence_bit G ia, vertex, glue, ia, ja, show j ≥ a by omega,
        G.adj_comm (L.right (j-a)) (L.left i)]
  · rw [crossing, ite_eq_right ia, read_pack valid _ (show i-a < b by omega)]
    by_cases ja : j < a
    · simp [rows, incidence_bit G ja, vertex, glue, ia, ja]
    · simp [rows, incidence, word_bit, ia, ja]

theorem model : Internal (a+b) (L.interior G) where
  bound := fun _ _ => word_lt _ _
  symm := by
    intro i hi j hj
    apply Bool.eq_iff_iff.mpr
    rw [L.interior_bit G i j hj, L.interior_bit G j i hi, Finset.mem_inter,
      Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset, own_iff, own_iff]
    exact and_congr (G.adj_comm _ _) (iff_comm)

theorem weight_interior (i : ℕ) :
    weight (a+b) (L.interior G i) = into G (L.vertex i) (own L.A (L.vertex i)) :=
  L.labels.measure_all (L.interior_bit G i)

theorem weight_crossing {i : ℕ} (hi : i < a+b) :
    weight (a+b) (crossing a b (L.matrix G) i) =
      into G (L.vertex i) (own L.A (L.vertex i))ᶜ :=
  L.labels.measure_all (L.crossing_bit G hi)

theorem sum_weights {i : ℕ} (hi : i < a+b) :
    weight (a+b) (crossing a b (L.matrix G) i) + weight (a+b) (L.interior G i) =
      G.degree (L.vertex i) := by
  rw [L.weight_crossing G hi, L.weight_interior G i, Nat.add_comm, split_degree]

theorem within_capacity (bound : ∀ x, G.degree x ≤ 5) (input : promise G L.A)
    (i : ℕ) (hi : i < a+b) :
    weight (a+b) (L.interior G i) ≤ caps a b (L.matrix G) i := by
  have total := L.sum_weights G hi
  have degree := bound (L.vertex i)
  have first := L.first.size
  have last := L.last.size
  unfold caps capacity
  rcases input with ⟨centre, hard⟩ | ⟨apart, valid⟩
  · rw [ite_eq_left (beq_iff_eq.mpr (show a = b+2 by omega))]
    split
    · rename_i onLeft
      have member := (L.side hi).mpr onLeft
      have better := hard _ member
      rw [L.weight_interior G, L.weight_crossing G hi, own, ite_eq_left member] at total ⊢
      omega
    · omega
  · rw [ite_eq_right (mt beq_iff_eq.mp (show a ≠ b+2 by omega))]
    have ok : into G (L.vertex i) (own L.A (L.vertex i)) ≤ (G.degree (L.vertex i)+1)/2 :=
      valid _
    rw [← L.weight_interior G] at ok
    omega

theorem available (small : a+b ≤ 12) (bound : ∀ x, G.degree x ≤ 5)
    (input : promise G L.A) :
    permits (a+b) (L.interior G) (initially a b (L.matrix G)) := by
  intro i hi
  have fits := L.within_capacity G bound input
  have bounded := (L.model G).bound i hi
  rw [initially, Nat.testBit_and, Bool.and_eq_true, below_total small bounded,
    below_iff small bounded]
  refine ⟨Nat.lt_succ_of_le (fits i hi), ?_⟩
  suffices none : ∀ j < a+b, (L.interior G i).testBit j = true →
      ((if i < a then sideB a b else full a) ||| blocked a b (L.matrix G) ||| 2^i).testBit j =
        false by
    rw [weight_eq, count_eq]
    apply Nat.lt_one_iff.mpr
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨range, clash⟩ := Finset.mem_filter.mp hj
    rw [Nat.testBit_and, Bool.and_eq_true] at clash
    exact Bool.false_ne_true ((none j (Finset.mem_range.mp range) clash.1).symm.trans clash.2)
  intro j hj member
  have h := (L.interior_bit G i j hj).mp member
  rw [Finset.mem_inter, G.mem_neighborFinset, own_iff, L.side hi, L.side hj] at h
  have distinct : i ≠ j := fun eq => h.1.ne (congrArg L.vertex eq)
  have positive : 0 < weight (a+b) (L.interior G j) := by
    rw [weight_eq, count_eq, Finset.card_pos]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,
      ((L.model G).symm i hi j hj).symm.trans member⟩⟩
  have nonzero := (positive.trans_le (fits j hj)).ne'
  have other : (if i < a then sideB a b else full a).testBit j = false := by
    by_cases left : i < a
    · simp [left, sideB, Nat.testBit_xor, full_bit, hj, h.2.mpr left]
    · simp [left, full_bit, show ¬ j < a by omega]
  simp [Nat.testBit_or, blocked, word_bit, other, nonzero, distinct]

end Layout

end

end Sidep.Quota.Minimum
