module

public import Quota.Minimum.Normal

/-!
# Choosing labels for the two sides of an arbitrary finite cut

Numbers outside the specified ranges have no meaning. Optimizing the
bounded numerical score of the crossing matrix avoids choosing a
representative from a quotient by graph isomorphism.
-/

@[expose] public section

namespace Sidep.Quota.Minimum

noncomputable section

variable {V : Type*} [DecidableEq V] {A S : Finset V} {a b n : ℕ} {f g : ℕ → V}

structure Labels (A : Finset V) (n : ℕ) (f : ℕ → V) : Prop where
  size : A.card = n
  image : (Finset.range n).image f = A

theorem labels_exist (v : V) (size : A.card = n) : ∃ f, Labels A n f := by
  let e : ↥A ≃ Fin n := Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans size)
  let f := fun i : ℕ => if hi : i < n then (e.symm ⟨i, hi⟩).val else v
  refine ⟨f, size, ?_⟩
  ext w
  constructor
  · intro hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    have lt := Finset.mem_range.mp hi
    simp [f, lt]
  · intro hw
    let i := e ⟨w, hw⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr i.isLt, ?_⟩
    simp [f, i.isLt, i]

theorem Labels.inside (lab : Labels A n f) {i : ℕ} (hi : i < n) : f i ∈ A := by
  rw [← lab.image]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩

theorem Labels.onto (lab : Labels A n f) {v : V} (member : v ∈ A) :
    ∃ i < n, f i = v := by
  rw [← lab.image] at member
  simpa [Finset.mem_image] using member

theorem Labels.inj (lab : Labels A n f) : Set.InjOn f ↑(Finset.range n) := by
  apply Finset.card_image_iff.mp
  rw [lab.image, lab.size, Finset.card_range]

theorem Labels.reorder (lab : Labels A n f) {p : ℕ → ℕ} (perm : Permutes n p) :
    Labels A n (f ∘ p) := by
  have same : (Finset.range n).image p = Finset.range n := by
    have inj : Set.InjOn p ↑(Finset.range n) := by
      intro x hx y hy eq
      exact perm.inj _ (Finset.mem_range.mp hx) _ (Finset.mem_range.mp hy) eq
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (perm.within i (Finset.mem_range.mp hi))
    · rw [Finset.card_image_iff.mpr inj]
  refine ⟨lab.size, ?_⟩
  rw [← Finset.image_image, same, lab.image]

theorem Labels.measure (lab : Labels A n f) (z : ℕ) (S : Finset V)
    (bits : ∀ i < n, (z.testBit i = true ↔ f i ∈ S)) :
    weight n z = (S ∩ A).card := by
  let selected := (Finset.range n).filter (fun i => z.testBit i)
  have eq : selected.image f = S ∩ A := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨range, chosen⟩ := Finset.mem_filter.mp hi
      have lt := Finset.mem_range.mp range
      exact Finset.mem_inter.mpr ⟨(bits i lt).mp chosen, lab.inside lt⟩
    · intro hv
      obtain ⟨member, here⟩ := Finset.mem_inter.mp hv
      obtain ⟨i, hi, rfl⟩ := lab.onto here
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hi, (bits i hi).mpr member⟩, rfl⟩
  have inj : Set.InjOn f ↑selected := by
    intro i hi j hj
    exact lab.inj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
  rw [← eq, Finset.card_image_iff.mpr inj, weight_eq, count_eq]

variable [Fintype V]

def glue (a : ℕ) (f g : ℕ → V) (i : ℕ) := if i < a then f i else g (i-a)

theorem glue_labels (left : Labels A a f) (right : Labels Aᶜ b g) :
    Labels Finset.univ (a+b) (glue a f g) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.card_univ]
    have := Finset.card_compl_add_card A
    rw [← left.size, ← right.size]
    omega
  · ext v
    simp only [Finset.mem_univ, iff_true]
    by_cases member : v ∈ A
    · obtain ⟨i, hi, rfl⟩ := left.onto member
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), by simp [glue, hi]⟩
    · obtain ⟨j, hj, rfl⟩ := right.onto (Finset.mem_compl.mpr member)
      exact Finset.mem_image.mpr ⟨a+j, Finset.mem_range.mpr (by omega), by simp [glue]⟩

theorem glue_side (left : Labels A a f) (right : Labels Aᶜ b g) {i : ℕ}
    (hi : i < a+b) : glue a f g i ∈ A ↔ i < a := by
  by_cases lt : i < a
  · simp [glue, lt, left.inside lt]
  · have out := Finset.mem_compl.mp (right.inside (show i-a < b by omega))
    simp [glue, lt, out]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def incidence (a : ℕ) (f g : ℕ → V) (j : ℕ) :=
  word a (fun i => decide (G.Adj (g j) (f i)))

omit [DecidableEq V] [Fintype V] in
theorem incidence_bit {i : ℕ} (hi : i < a) (j : ℕ) :
    (incidence G a f g j).testBit i = true ↔ G.Adj (g j) (f i) := by
  simp [incidence, word_bit, hi]

theorem row_degree (left : Labels A a f) (j : ℕ) :
    weight a (incidence G a f g j) = into G (g j) A := by
  apply left.measure
  intro i hi
  rw [incidence_bit G hi, G.mem_neighborFinset]

theorem column_degree (right : Labels Aᶜ b g) {i : ℕ} (hi : i < a) :
    weight b (column a b (pack a (incidence G a f g) b) i) = into G (f i) Aᶜ := by
  apply right.measure
  intro j hj
  rw [column_bit (rows := incidence G a f g) (fun _ _ => word_lt _ _) _ j hj,
    incidence_bit G hi, G.mem_neighborFinset, G.adj_comm]

omit [DecidableEq V] [Fintype V] in
theorem reorder_incidence {rowOrder colOrder : ℕ → ℕ}
    (cols : Permutes a colOrder) (j : ℕ) :
    incidence G a (f ∘ colOrder) (g ∘ rowOrder) j =
      changeRow a (incidence G a f g) rowOrder colOrder j := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < a
  · simp [incidence, changeRow, word_bit, hi, cols.within _ hi]
  · simp [incidence, changeRow, word_bit, hi]

def base (a : ℕ) := (a+1) * 2^a

def rank (a : ℕ) (rows : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => rank a rows k * base a + priority a (rows k)

private theorem priority_lt {x : ℕ} (valid : x < 2^a) :
    priority a x < base a := by
  have lt : weight a x ≤ a := by rw [weight_eq]; exact count_le _ _
  have := Nat.mul_le_mul_right (2^a) lt
  rw [priority, base, Nat.succ_mul]
  omega

private theorem rank_lt {r : ℕ → ℕ} (valid : ∀ i, r i < 2^a) (k : ℕ) :
    rank a r k < base a ^ k := by
  induction k with
  | zero => simp [rank]
  | succ k ih =>
    have le := Nat.mul_le_mul_right (base a) ih
    rw [Nat.succ_mul] at le
    rw [rank, Nat.pow_succ]
    have := priority_lt (valid k)
    omega

private theorem rank_at {r s : ℕ → ℕ} (valid : ∀ i, r i < 2^a)
    (le : rank a s b ≤ rank a r b) {j : ℕ} (hj : j < b)
    (same : ∀ i < j, s i = r i) : priority a (s j) ≤ priority a (r j) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [rank, rank] at le
    by_cases last : j = b
    · subst j
      have eq : rank a s b = rank a r b := by
        clear le ih hj
        induction b with
        | zero => rfl
        | succ b ih =>
          rw [rank, rank, same b (by omega), ih (fun i hi => same i (by omega))]
      rw [eq] at le
      omega
    · apply ih _ (by omega)
      by_contra bad
      have more := Nat.mul_le_mul_right (base a) (show rank a r b + 1 ≤ rank a s b by omega)
      rw [Nat.succ_mul] at more
      have := priority_lt (valid b)
      omega

theorem greatest_labels (initialLeft : Labels A a f) (initialRight : Labels Aᶜ b g) :
    ∃ left right, Labels A a left ∧ Labels Aᶜ b right ∧ Greatest a b (incidence G a left right) := by
  classical
  let candidates := (Finset.range (base a ^ b)).filter fun k =>
    ∃ l r, Labels A a l ∧ Labels Aᶜ b r ∧ rank a (incidence G a l r) b = k
  have member (l r) (hl : Labels A a l) (hr : Labels Aᶜ b r) :
      rank a (incidence G a l r) b ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (rank_lt (fun _ => word_lt _ _) b),
      l, r, hl, hr, rfl⟩
  obtain ⟨k, hk, best⟩ := Finset.exists_max_image candidates id
    ⟨_, member f g initialLeft initialRight⟩
  obtain ⟨l, r, hl, hr, eq⟩ := (Finset.mem_filter.mp hk).2
  refine ⟨l, r, hl, hr, ?_⟩
  intro rowOrder colOrder rows cols j hj prev
  have le := best _ (member _ _ (hl.reorder cols) (hr.reorder rows))
  simp only [id_eq, ← eq] at le
  have same := reorder_incidence G (f := l) (g := r) (rowOrder := rowOrder) cols
  rw [← same j]
  exact rank_at (fun _ => word_lt _ _) le hj (fun i hi => (same i).trans (prev i hi))

theorem normal_labels (bound : ∀ v, G.degree v ≤ 5)
    (left : Labels A a f) (right : Labels Aᶜ b g) (input : promise G A)
    (best : Greatest a b (incidence G a f g)) :
    Normal a b (incidence G a f g) := by
  refine ⟨fun _ _ => word_lt _ _, ?_, ?_, best⟩
  · intro i _
    rw [row_degree G left]
    have := split_degree G (g i) A
    have := bound (g i)
    omega
  · intro centre i hi
    rw [column_degree G right hi]
    rcases input with ⟨_, hard⟩ | ⟨apart, _⟩
    · have := hard _ (left.inside hi)
      omega
    · rw [left.size, right.size] at apart
      omega

end

end Sidep.Quota.Minimum
