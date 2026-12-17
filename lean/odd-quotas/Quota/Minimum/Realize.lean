module

public import Quota.Minimum.Layout

/-! # Turning a successful replay into a graph colouring -/

@[expose] public section

namespace Sidep.Quota.Minimum

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {a b : ℕ}

private theorem split_into (N C D : Finset V) :
    ((N ∩ Cᶜ) ∩ D).card + ((N ∩ C) ∩ D).card = (N ∩ D).card := by
  have h := Finset.card_sdiff_add_card_inter (N ∩ D) C
  rw [Finset.sdiff_eq_inter_compl, Finset.inter_right_comm N D Cᶜ,
    Finset.inter_right_comm N D C] at h
  exact h

namespace Layout

variable (L : Layout V a b) (G : SimpleGraph V) [DecidableRel G.Adj]

theorem valid_target (small : a+b ≤ 12) (bound : ∀ x, G.degree x ≤ 5)
    {target : ℕ} (ok : accepts a b (L.matrix G) (L.interior G) target) :
    weaklyExternal G (decode (a+b) L.vertex target) := by
  let C := decode (a+b) L.vertex target
  intro x
  obtain ⟨i, hi, rfl⟩ := L.labels.onto (Finset.mem_univ x)
  have enough := (reject_iff small ((L.model G).bound i hi)
    (crossing a b (L.matrix G) i) ((L.sum_weights G hi).trans_le (bound _))
    (target := target) (i := i)).mp (ok i hi)
  have opposite := L.opposite_bit target hi
  rw [L.sum_weights G hi,
    L.labels.measure_both (L.crossing_bit G hi) opposite,
    L.labels.measure_both (L.interior_bit G i) opposite, split_into] at enough
  change G.degree (L.vertex i) / 2 ≤ into G (L.vertex i) (own C (L.vertex i))ᶜ at enough
  change into G (L.vertex i) (own C (L.vertex i)) ≤ (G.degree (L.vertex i) + 1) / 2
  have := split_degree G (L.vertex i) (own C (L.vertex i))
  omega

/-- No step here assumes that `G` is connected. In particular, a row of
zeros is allowed to describe an isolated vertex on either side. -/
theorem realize (small : a+b ≤ 12) (bound : ∀ x, G.degree x ≤ 5)
    (input : promise G L.A) (best : Greatest a b (incidence G a L.left L.right))
    (complete : Complete a b) {W : Finset V} (odd : Odd W.card) :
    ∃ C : Finset V, C.card = b + 1 ∧ weaklyExternal G C ∧ compatible L.A W C := by
  have normal := normal_labels G bound L.first L.last input best
  obtain ⟨program, checked⟩ := complete_board (normal.survives (by omega)) complete
  let z := encode (a+b) L.vertex W
  have hz : z < 2^(a+b) := word_lt _ _
  have bits : ∀ j < a+b, z.testBit j = true ↔ L.vertex j ∈ W :=
    fun _ hj => encode_bit hj W
  have count := L.labels.measure_all bits
  obtain ⟨target, size, accepted, sign⟩ := board_sound small (L.model G)
    (L.available G small bound input) hz (by rw [count]; exact odd)
    (program := program) checked
  have targetBits := fun j (hj : j < a+b) => L.labels.decode_bit hj target
  refine ⟨decode (a+b) L.vertex target, (L.labels.measure_all targetBits).symm.trans size,
    L.valid_target G small bound accepted, ?_⟩
  unfold compatible
  rw [L.first.size, L.last.size]
  rw [L.labels.measure_both bits L.small_bit, L.labels.measure_both bits targetBits,
    count] at sign
  exact sign

end Layout

theorem test_of_complete (G : SimpleGraph V) [DecidableRel G.Adj]
    (bound : ∀ x, G.degree x ≤ 5) (small : a+b ≤ 12) (complete : Complete a b) :
    StepTest G a b := by
  intro A W size other input odd
  have pos : 0 < W.card := by rw [Nat.odd_iff] at odd; omega
  obtain ⟨v, _⟩ := Finset.card_pos.mp pos
  obtain ⟨f, first⟩ := labels_exist v size
  obtain ⟨g, last⟩ := labels_exist v other
  obtain ⟨l, r, hl, hr, best⟩ := greatest_labels G first last
  let L : Layout V a b := ⟨A, l, r, hl, hr⟩
  exact L.realize G small bound input best complete odd

theorem all_of_complete (G : SimpleGraph V) [DecidableRel G.Adj]
    (bound : ∀ x, G.degree x ≤ 5) (small : Fintype.card V ≤ 12)
    (complete : ∀ a b, a+b ≤ 12 → ((a = b+2 ∧ 2 ≤ b) ∨ b+3 ≤ a) → Complete a b) :
    allQuotas (weaklyExternal G) :=
  all_of_tests (fun a b h pairs => test_of_complete G bound h (complete a b h pairs)) small

end Sidep.Quota.Minimum
