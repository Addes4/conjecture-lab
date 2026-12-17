module

public import Quota.Subcubic

/-!
# Reducing a gap to two kinds of ordered cuts

Away from the centre we need to grow the smaller class by one while
preserving the sign of its strict majority test on an odd set. At the
centre we first take a maximum bisection. If it is illegal then *every*
vertex on the larger side of an optimal split one step away from the
centre has at least two more crossing than internal edges. No legality
condition is imposed on the smaller side in this case.
-/

@[expose] public section

namespace Sidep.Quota.Minimum

open Subcubic (reverse_external interval_of_inward spend)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def into (v : V) (A : Finset V) : ℕ := (G.neighborFinset v ∩ A).card

def between (A B : Finset V) : ℕ := ∑ v ∈ A, into G v B

def cut (A : Finset V) : ℕ := between G A Aᶜ

theorem split_degree (v : V) (A : Finset V) :
    into G v A + into G v Aᶜ = G.degree v := by
  have h := Finset.card_sdiff_add_card_inter (G.neighborFinset v) A
  rw [Finset.sdiff_eq_inter_compl, G.card_neighborFinset_eq_degree, Nat.add_comm] at h
  exact h

theorem between_symm (A B : Finset V) : between G A B = between G B A := by
  have expand (v : V) (S : Finset V) :
      into G v S = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
    have e : G.neighborFinset v ∩ S = S.filter (G.Adj v) := by
      ext w
      simp [and_comm]
    rw [into, e, Finset.card_filter]
  unfold between
  simp_rw [expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  have symm : G.Adj w v ↔ G.Adj v w := G.adj_comm w v
  simp only [symm]

theorem cut_compl (A : Finset V) : cut G Aᶜ = cut G A := by
  rw [cut, compl_compl, between_symm]
  rfl

theorem cut_insert {A : Finset V} {v : V} (hv : v ∉ A) :
    cut G (insert v A) + into G v A = cut G A + into G v Aᶜ := by
  let C := (insert v A)ᶜ
  have outside : v ∉ C := by simp [C]
  have eq : Aᶜ = insert v C := by
    ext x
    by_cases h : x = v <;> simp [h, C, hv]
  have same : into G v Aᶜ = into G v C := by
    rw [into, into, eq]
    congr 1
    ext w
    by_cases h : w = v <;> simp [h]
  have old : cut G A = into G v A + between G A C := by
    rw [cut, eq, between_symm, between, Finset.sum_insert outside,
      between_symm G A C]
    rfl
  have new : cut G (insert v A) = into G v C + between G A C := by
    rw [cut, between, Finset.sum_insert hv]
    rfl
  rw [old, new, same]
  omega

theorem greater_cut {A : Finset V} {v : V} (hv : v ∈ A)
    (bad : into G v Aᶜ + 2 ≤ into G v A) :
    ∃ B : Finset V, B.card = Aᶜ.card + 1 ∧ cut G A + 2 ≤ cut G B := by
  have out : v ∉ Aᶜ := by simpa using hv
  refine ⟨insert v Aᶜ, Finset.card_insert_of_notMem out, ?_⟩
  have e := cut_insert G out
  rw [cut_compl, compl_compl] at e
  omega

theorem improve {A : Finset V} (illegal : ¬ weaklyExternal G A) :
    ∃ B : Finset V, (B.card = A.card + 1 ∨ B.card = Aᶜ.card + 1) ∧
      cut G A + 2 ≤ cut G B := by
  obtain ⟨v, bad⟩ := not_forall.mp illegal
  have degree := split_degree G v A
  by_cases member : v ∈ A
  · rw [ite_eq_left member] at bad
    change ¬ into G v A ≤ _ at bad
    obtain ⟨B, size, more⟩ := greater_cut G member (by omega)
    exact ⟨B, Or.inr size, more⟩
  · rw [ite_eq_right member] at bad
    change ¬ into G v Aᶜ ≤ _ at bad
    have inside : v ∈ Aᶜ := Finset.mem_compl.mpr member
    obtain ⟨B, size, more⟩ := greater_cut G inside (by rw [compl_compl]; omega)
    rw [compl_compl] at size
    rw [cut_compl] at more
    exact ⟨B, Or.inl size, more⟩

theorem exists_legal : ∃ A, weaklyExternal G A := by
  obtain ⟨A, _, best⟩ := Finset.exists_max_image Finset.univ (cut G) ⟨∅, Finset.mem_univ _⟩
  refine ⟨A, ?_⟩
  by_contra illegal
  obtain ⟨B, _, more⟩ := improve G illegal
  have := best B (Finset.mem_univ _)
  omega

def rigid (A : Finset V) : Prop :=
  ∀ v ∈ A, into G v A + 2 ≤ into G v Aᶜ

theorem rigid_of_missing {m : ℕ} (order : Fintype.card V = 2 * m)
    (missing : ¬ ∃ A : Finset V, weaklyExternal G A ∧ A.card = m) :
    ∃ A : Finset V, A.card = m + 1 ∧ rigid G A := by
  let level := fun k => (Finset.univ : Finset (Finset V)).filter (fun A => A.card = k)
  have mem (k) (A : Finset V) : A ∈ level k ↔ A.card = k := by simp [level]
  obtain ⟨P, _, size⟩ := Finset.exists_subset_card_eq
    (show m ≤ (Finset.univ : Finset V).card by rw [Finset.card_univ]; omega)
  obtain ⟨B, inB, best⟩ := Finset.exists_max_image (level m) (cut G) ⟨P, (mem _ _).mpr size⟩
  have count := (mem _ _).mp inB
  obtain ⟨C, sizes, more⟩ := improve G (A := B) (fun legal => missing ⟨B, legal, count⟩)
  have both := Finset.card_compl_add_card B
  have start : C ∈ level (m + 1) := (mem _ _).mpr (by omega)
  obtain ⟨A, hA, opt⟩ := Finset.exists_max_image (level (m+1)) (cut G) ⟨C, start⟩
  have bigger := opt C start
  have top := (mem _ _).mp hA
  refine ⟨A, top, ?_⟩
  intro v hv
  have out : v ∉ Aᶜ := by simpa using hv
  have delta := cut_insert G out
  rw [cut_compl, compl_compl] at delta
  have back : insert v Aᶜ ∈ level m := by
    rw [mem, Finset.card_insert_of_notMem out]
    have := Finset.card_compl_add_card A
    omega
  have := best _ back
  omega

/-- The two promises handed to the finite checker. `A` is the larger
side. Its complement may be either the positive or the negative class. -/
def promise (A : Finset V) : Prop :=
  (A.card = Aᶜ.card + 2 ∧ rigid G A) ∨
  (Aᶜ.card + 3 ≤ A.card ∧ weaklyExternal G A)

def compatible (A W C : Finset V) : Prop :=
  A.card = Aᶜ.card + 2 ∨
    ((W ∩ Aᶜ).card ≤ W.card / 2 ↔ (W ∩ C).card ≤ W.card / 2)

def StepTest (a b : ℕ) : Prop :=
  ∀ A W : Finset V, A.card = a → Aᶜ.card = b → promise G A → Odd W.card →
    ∃ C : Finset V, C.card = b + 1 ∧ weaklyExternal G C ∧ compatible A W C

def Tests : Prop :=
  ∀ a b, a + b ≤ 12 → ((a = b + 2 ∧ 2 ≤ b) ∨ b + 3 ≤ a) → StepTest G a b

variable {G}

omit [DecidableEq V] in
theorem singleton_region (positive : 0 < Fintype.card V) : ∃ W : Finset V, Odd W.card := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp positive
  exact ⟨{v}, by simp⟩

theorem bisection (tests : Tests G) (small : Fintype.card V ≤ 12)
    {m : ℕ} (order : Fintype.card V = 2 * m) :
    ∃ A : Finset V, weaklyExternal G A ∧ A.card = m := by
  by_contra missing
  obtain ⟨A, count, hard⟩ := rigid_of_missing G order missing
  have total := Finset.card_compl_add_card A
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have enough : 2 ≤ Aᶜ.card := by
    have le : into G v Aᶜ ≤ Aᶜ.card := Finset.card_le_card Finset.inter_subset_right
    have := hard v hv
    omega
  obtain ⟨W, odd⟩ := singleton_region (V := V) (by omega)
  obtain ⟨C, size, legal, _⟩ :=
    tests A.card Aᶜ.card (by omega) (.inl ⟨by omega, enough⟩)
      A W rfl rfl (.inl ⟨by omega, hard⟩) odd
  exact missing ⟨C, legal, by omega⟩

theorem orient {A U : Finset V} {k : ℕ} (eligible : U.card / 2 ≤ k)
    (legal : weaklyExternal G A) :
    attainable (weaklyExternal G) U k A.card ∨ attainable (weaklyExternal G) U k Aᶜ.card := by
  by_cases fits : (U ∩ A).card ≤ k
  · exact .inl ⟨A, legal, rfl, fits⟩
  · refine .inr ⟨Aᶜ, reverse_external legal, rfl, ?_⟩
    rw [← Finset.sdiff_eq_inter_compl]
    have := Finset.card_sdiff_add_card_inter U A
    omega

theorem inward (tests : Tests G) (small : Fintype.card V ≤ 12)
    {A U : Finset V} {k : ℕ} {positive : Bool} (eligible : U.card / 2 ≤ k)
    (legal : weaklyExternal G A) (fits : spend positive U A ≤ k)
    (large : Aᶜ.card + 2 ≤ A.card) :
    ∃ B : Finset V, weaklyExternal G B ∧ B.card + 1 = A.card ∧ spend positive U B ≤ k := by
  have total := Finset.card_compl_add_card A
  by_cases centre : A.card = Aᶜ.card + 2
  · obtain ⟨C, ok, size⟩ := bisection tests small (m := Aᶜ.card + 1) (by omega)
    have := Finset.card_compl_add_card C
    by_cases paid : spend positive U C ≤ k
    · exact ⟨C, ok, by omega, paid⟩
    · refine ⟨Cᶜ, reverse_external ok, by omega, ?_⟩
      have := Subcubic.spend_reverse (positive := positive) (U := U) (A := C)
      omega
  have step (W) := tests A.card Aᶜ.card (by omega) (.inr (by omega))
    A W rfl rfl (.inr ⟨by omega, legal⟩)
  by_cases active : k < U.card
  · obtain ⟨W, _, odd, paid, lift⟩ :=
      shrink (plus := if positive then A else Aᶜ) eligible active fits
    obtain ⟨C, size, ok, same⟩ := step W odd
    have equiv := same.resolve_left centre
    have := Finset.card_compl_add_card C
    refine ⟨Cᶜ, reverse_external ok, by omega, lift _ ?_⟩
    cases positive
    · simpa using equiv.mp paid
    · simp only [↓reduceIte] at paid ⊢
      have split := Finset.card_sdiff_add_card_inter W A
      have other := Finset.card_sdiff_add_card_inter W C
      rw [Finset.sdiff_eq_inter_compl] at split other
      have := Nat.odd_iff.mp odd
      omega
  · obtain ⟨W, odd⟩ := singleton_region (V := V) (by omega)
    obtain ⟨C, size, ok, _⟩ := step W odd
    have := Finset.card_compl_add_card C
    exact ⟨Cᶜ, reverse_external ok, by omega,
      (Finset.card_le_card Finset.inter_subset_left).trans (by omega)⟩

theorem all_of_tests (tests : Tests G) (small : Fintype.card V ≤ 12) :
    allQuotas (weaklyExternal G) := by
  intro U k eligible
  apply interval_of_inward (n := Fintype.card V)
  · obtain ⟨A, legal⟩ := exists_legal G
    rcases orient eligible legal with h | h <;> exact ⟨_, h⟩
  · rintro s ⟨P, legal, size, fits⟩ minor
    have paid : spend false U Pᶜ ≤ k := by simpa [spend] using fits
    have := Finset.card_compl_add_card P
    obtain ⟨B, ok, count, pay⟩ :=
      inward tests small eligible (reverse_external legal) paid (by rw [compl_compl]; omega)
    have := Finset.card_compl_add_card B
    exact ⟨Bᶜ, reverse_external ok, by omega, pay⟩
  · rintro s ⟨P, legal, size, fits⟩ major
    have := Finset.card_compl_add_card P
    obtain ⟨B, ok, count, pay⟩ :=
      inward tests small eligible legal (positive := true) fits (by omega)
    exact ⟨B, ok, by omega, pay⟩

end Sidep.Quota.Minimum
