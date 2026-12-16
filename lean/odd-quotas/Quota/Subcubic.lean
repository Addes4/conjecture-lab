module

public import Quota

/-!
# Quotas in maximum degree three

The larger class is `A`, regardless of which sign it has. Assign each of
its vertices having an opposite neighbour to such a neighbour. The fibres
are stars. An optimal assignment lets us flip positive-gain stars together
and propagate a claw along alternating edges by moving one leaf at a time.
-/

@[expose] public section

namespace Sidep.Quota
namespace Subcubic

variable {V : Type*} [DecidableEq V] {A S U : Finset V} {x y : V}

def flip (A S : Finset V) : Finset V := (A \ S) ∪ (S \ A)

theorem mem_flip : x ∈ flip A S ↔ if x ∈ S then x ∉ A else x ∈ A := by
  by_cases h : x ∈ S <;> simp [flip, h]

def Across (A : Finset V) (x y : V) : Prop := ¬ (x ∈ A ↔ y ∈ A)

omit [DecidableEq V] in
theorem Across.symm (h : Across A x y) : Across A y x := fun same => h same.symm

theorem Across.preserved (h : Across A x y) (together : x ∈ S ↔ y ∈ S) :
    Across (flip A S) x y := by
  simp only [Across, mem_flip, together]
  split
  · exact fun same => h (not_iff_not.mp same)
  · exact h

variable {G : SimpleGraph V}

section Existence

variable [Fintype V] [DecidableRel G.Adj]

def Covered (G : SimpleGraph V) (A : Finset V) (x : V) : Prop :=
  ∃ y, G.Adj x y ∧ Across A x y

theorem covered_iff : Covered G A x ↔
    ((G.neighborFinset x) \ (if x ∈ A then A else Aᶜ)).Nonempty := by
  by_cases hx : x ∈ A <;> simp [Covered, Across, Finset.Nonempty, hx]

theorem external_iff (bound : ∀ v, G.degree v ≤ 3) :
    weaklyExternal G A ↔ ∀ x, 2 ≤ G.degree x → Covered G A x := by
  unfold weaklyExternal
  apply forall_congr'
  intro v
  rw [covered_iff, ← Finset.card_pos]
  have split := Finset.card_sdiff_add_card_inter (G.neighborFinset v)
    (if v ∈ A then A else Aᶜ)
  rw [G.card_neighborFinset_eq_degree] at split
  have := bound v
  omega

theorem reverse_external (legal : weaklyExternal G A) : weaklyExternal G Aᶜ := by
  intro v
  by_cases h : v ∈ A <;> simpa [h] using legal v

/-- Maximizing the number of covered vertices suffices: reversing an
uncovered nonisolated vertex gains it without losing any covered vertex. -/
theorem exists_external (bound : ∀ v, G.degree v ≤ 3) :
    ∃ A, weaklyExternal G A := by
  classical
  let coveredSet := fun A : Finset V => Finset.univ.filter (Covered G A)
  obtain ⟨A, _, best⟩ := Finset.exists_max_image Finset.univ
    (fun A => (coveredSet A).card) ⟨∅, Finset.mem_univ _⟩
  refine ⟨A, (external_iff bound).mpr ?_⟩
  intro v large
  by_contra missed
  obtain ⟨w, adj⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
  have same : v ∈ A ↔ w ∈ A := by
    by_contra different
    exact missed ⟨w, adj, different⟩
  have gained : Covered G (flip A {v}) v := by
    refine ⟨w, adj, ?_⟩
    simp [Across, mem_flip, adj.ne.symm, same]
  have strict : coveredSet A ⊂ coveredSet (flip A {v}) := by
    constructor
    · intro a ha
      obtain ⟨b, edge, different⟩ := (Finset.mem_filter.mp ha).2
      have av : a ≠ v := by
        rintro rfl
        exact missed ⟨b, edge, different⟩
      have bv : b ≠ v := by
        rintro rfl
        exact missed ⟨a, edge.symm, different.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        b, edge, different.preserved (by simp [av, bv])⟩
    · intro back
      exact missed (Finset.mem_filter.mp
        (back (Finset.mem_filter.mpr ⟨Finset.mem_univ _, gained⟩))).2
  exact (Finset.card_lt_card strict).not_ge (best _ (Finset.mem_univ _))

theorem quota_nonempty (bound : ∀ v, G.degree v ≤ 3)
    {k : ℕ} (eligible : U.card / 2 ≤ k) :
    ∃ size, attainable (weaklyExternal G) U k size := by
  obtain ⟨A, legal⟩ := exists_external bound
  by_cases fits : (U ∩ A).card ≤ k
  · exact ⟨_, A, legal, rfl, fits⟩
  · refine ⟨_, Aᶜ, reverse_external legal, rfl, ?_⟩
    rw [← Finset.sdiff_eq_inter_compl]
    have := Finset.card_sdiff_add_card_inter U A
    omega

/-- No step across the middle is required, even in odd order. -/
theorem interval_of_inward {n : ℕ} {spectrum : ℕ → Prop}
    (inhabited : ∃ s, spectrum s)
    (up : ∀ s, spectrum s → 2 * s + 2 ≤ n → spectrum (s + 1))
    (down : ∀ s, spectrum s → n + 2 ≤ 2 * s → spectrum (s - 1)) :
    interval spectrum := by
  refine ⟨inhabited, ?_⟩
  intro left right middle low high lower upper
  by_cases first : 2 * middle ≤ n
  · have steps : ∀ d, left + d ≤ middle → spectrum (left + d) := by
      intro d
      induction d with
      | zero => exact fun _ => low
      | succ d ih =>
        intro h
        exact up (left + d) (ih (by omega)) (by omega)
    simpa [Nat.add_sub_of_le lower] using steps (middle - left) (by omega)
  · have steps : ∀ d, middle + d ≤ right → spectrum (right - d) := by
      intro d
      induction d with
      | zero => exact fun _ => high
      | succ d ih =>
        intro h
        rw [← Nat.sub_sub]
        exact down _ (ih (by omega)) (by omega)
    simpa [Nat.sub_sub_self upper] using steps (right - middle) (by omega)

end Existence

/-! ## A star assignment and a local exchange -/

variable {f g : V → V} {b c : V}

def Attaches (G : SimpleGraph V) (A : Finset V) (x : V) : Prop :=
  x ∈ A ∧ ∃ b, G.Adj x b ∧ b ∉ A

structure Assignment (G : SimpleGraph V) (A : Finset V) (f : V → V) : Prop where
  link : ∀ x, Attaches G A x → G.Adj x (f x) ∧ f x ∉ A
  fix : ∀ x, ¬ Attaches G A x → f x = x

omit [DecidableEq V] in
theorem Assignment.fixed (ok : Assignment G A f) (hb : b ∉ A) : f b = b :=
  ok.fix b (fun h => hb h.1)

omit [DecidableEq V] in
theorem Assignment.in_class (ok : Assignment G A f) (hb : f x ∈ A) : f x = x :=
  ok.fix x (fun h => (ok.link x h).2 hb)

def children (A : Finset V) (f : V → V) (b : V) : Finset V :=
  A.filter (fun x => f x = b)

def load (A : Finset V) (f : V → V) (b : V) : ℕ := (children A f b).card

theorem Assignment.child_edge (ok : Assignment G A f) (hb : b ∉ A)
    (hx : x ∈ children A f b) : G.Adj x b := by
  obtain ⟨inA, parent⟩ := Finset.mem_filter.mp hx
  have attaches : Attaches G A x := by
    by_contra h
    have : x = b := (ok.fix x h).symm.trans parent
    exact hb (this ▸ inA)
  exact parent ▸ (ok.link x attaches).1

theorem Assignment.move (ok : Assignment G A f) (hx : x ∈ A) (src : f x = b)
    (edge : G.Adj x c) (dest : c ∉ A) (diff : b ≠ c) :
    ∃ g, Assignment G A g ∧ load A g b + 1 = load A f b ∧ load A g c = load A f c + 1 ∧
      ∀ d, d ≠ b → d ≠ c → load A g d = load A f d := by
  let g := fun v => if v = x then c else f v
  have attaches : Attaches G A x := ⟨hx, c, edge, dest⟩
  refine ⟨g, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v hv
    by_cases h : v = x
    · subst v
      simpa [g] using And.intro edge dest
    · simpa [g, h] using ok.link v hv
  · intro v hv
    have h : v ≠ x := by
      rintro rfl
      exact hv attaches
    simpa [g, h] using ok.fix v hv
  · have shrunk : children A g b = (children A f b).erase x := by
      ext v
      by_cases h : v = x <;> simp [children, g, h, diff.symm]
    unfold load
    rw [shrunk]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hx, src⟩)
  · have enlarged : children A g c = insert x (children A f c) := by
      ext v
      by_cases h : v = x <;> simp [children, g, h, hx]
    have absent : x ∉ children A f c := by simp [children, src, diff]
    unfold load
    rw [enlarged, Finset.card_insert_of_notMem absent]
  · intro d db dc
    have unchanged : children A g d = children A f d := by
      ext v
      by_cases h : v = x <;> simp [children, g, h, src, db.symm, dc.symm]
    rw [load, unchanged, load]

def penalty (n : ℕ) : ℕ := if n = 0 ∨ n = 3 then 1 else 0

variable [Fintype V]

/-- Minimize the number of empty fibres on the smaller side plus the number
of claws. Terms indexed by `A` are constant across all assignments. -/
def score (A : Finset V) (f : V → V) : ℕ :=
  ∑ v, penalty (load A f v)

structure Optimal (G : SimpleGraph V) (A : Finset V) (f : V → V) : Prop
    extends Assignment G A f where
  least : ∀ g, Assignment G A g → score A f ≤ score A g

theorem exists_optimal (G : SimpleGraph V) (A : Finset V) : ∃ f, Optimal G A f := by
  classical
  have choices : ∀ x, ∃ y, (Attaches G A x → G.Adj x y ∧ y ∉ A) ∧
      (¬ Attaches G A x → y = x) := by
    intro x
    by_cases h : Attaches G A x
    · obtain ⟨b, edge, dest⟩ := h.2
      exact ⟨b, fun _ => ⟨edge, dest⟩, fun hx => (hx h).elim⟩
    · exact ⟨x, fun hx => (h hx).elim, fun _ => rfl⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice choices
  have ok : Assignment G A f := ⟨fun x => (hf x).1, fun x => (hf x).2⟩
  let candidates := Finset.univ.filter (Assignment G A)
  have mem (g : V → V) : g ∈ candidates ↔ Assignment G A g := by simp [candidates]
  obtain ⟨g, hg, best⟩ := Finset.exists_min_image candidates (score A) ⟨f, (mem f).mpr ok⟩
  exact ⟨g, (mem g).mp hg, fun h hh => best _ ((mem h).mpr hh)⟩

theorem score_change (diff : b ≠ c)
    (stable : ∀ d, d ≠ b → d ≠ c → load A g d = load A f d) :
    score A g + penalty (load A f b) + penalty (load A f c) =
      score A f + penalty (load A g b) + penalty (load A g c) := by
  have hc : c ∈ (Finset.univ : Finset V).erase b := by simp [diff.symm]
  have eq : ∑ d ∈ (Finset.univ.erase b).erase c, penalty (load A g d) =
      ∑ d ∈ (Finset.univ.erase b).erase c, penalty (load A f d) := by
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨dc, hd⟩ := Finset.mem_erase.mp hd
    rw [stable d (Finset.mem_erase.mp hd).1 dc]
  unfold score
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b), ← Finset.sum_erase_add _ _ hc,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ b), ← Finset.sum_erase_add _ _ hc, eq]
  omega

private theorem penalty_exchange {i j : ℕ} (rich : 2 ≤ i) (hi : i ≤ 3) (hj : j ≤ 2)
    (least : penalty i + penalty j ≤ penalty (i - 1) + penalty (j + 1)) :
    1 ≤ j ∧ (i = 3 → j = 2) := by
  have paid : penalty (i - 1) = 0 := ite_eq_right (by omega)
  by_cases small : j ≤ 1
  · have free : penalty (j + 1) = 0 := ite_eq_right (by omega)
    constructor
    · by_contra h
      have : penalty j = 1 := ite_eq_left (by omega)
      omega
    · intro claw
      have : penalty i = 1 := ite_eq_left (by omega)
      omega
  · omega

variable [DecidableRel G.Adj]

theorem Assignment.children_subset (ok : Assignment G A f) (hb : b ∉ A) :
    children A f b ⊆ G.neighborFinset b := by
  intro a ha
  exact (G.mem_neighborFinset b a).mpr (ok.child_edge hb ha).symm

theorem Assignment.load_le (ok : Assignment G A f) (bound : ∀ v, G.degree v ≤ 3)
    (hb : b ∉ A) : load A f b ≤ 3 := by
  have h := Finset.card_le_card (ok.children_subset hb)
  rw [G.card_neighborFinset_eq_degree] at h
  exact h.trans (bound b)

/-- A star with at least two leaves cannot send one to an empty centre.
From a claw the only possible transfer is to a two-leaf star. It moves
the claw to the new centre and keeps the assignment optimal. -/
theorem Optimal.exchange (best : Optimal G A f) (bound : ∀ v, G.degree v ≤ 3)
    (hx : x ∈ A) (src : f x = b) (edge : G.Adj x c) (dest : c ∉ A)
    (diff : b ≠ c) (rich : 2 ≤ load A f b) :
    1 ≤ load A f c ∧ (load A f b = 3 → load A f c = 2 ∧
      ∃ g, Optimal G A g ∧ load A g c = 3 ∧
        ∀ d, d ≠ b → d ≠ c → load A g d = load A f d) := by
  have hb : b ∉ A := src ▸ (best.link x ⟨hx, c, edge, dest⟩).2
  obtain ⟨g, ok, dec, inc, stable⟩ := best.move hx src edge dest diff
  have maxSrc := best.load_le bound hb
  have maxDest := ok.load_le bound dest
  have delta := score_change diff stable
  have minScore := best.least _ ok
  have prices : penalty (load A f b) + penalty (load A f c) ≤
      penalty (load A f b - 1) + penalty (load A f c + 1) := by
    rw [← inc, show load A f b - 1 = load A g b by omega]
    omega
  have cases := penalty_exchange rich maxSrc (by omega) prices
  refine ⟨cases.1, fun claw => ?_⟩
  have pair := cases.2 claw
  have newClaw : load A g c = 3 := by omega
  have newPair : load A g b = 2 := by omega
  have tie : score A g = score A f := by
    rw [claw, pair, newClaw, newPair] at delta
    omega
  exact ⟨pair, g, ⟨ok, fun h hh => tie ▸ best.least h hh⟩, newClaw, stable⟩

/-! ## Legal flips -/

def stars (f : V → V) (S : Finset V) : Finset V :=
  Finset.univ.filter (fun x => f x ∈ S)

@[simp] theorem mem_stars : x ∈ stars f S ↔ f x ∈ S := by simp [stars]

/-- Flip any collection of stars with at least two leaves, together
with any singletons in `A`. Even a centre with no assigned child keeps
an opposite neighbour, by the first part of the exchange lemma. -/
theorem Optimal.legal_stars (best : Optimal G A f) (bound : ∀ v, G.degree v ≤ 3)
    (legal : weaklyExternal G A) (allowed : ∀ b ∈ S, b ∉ A → 2 ≤ load A f b) :
    weaklyExternal G (flip A (stars f S)) := by
  have together (a d : V) (ha : a ∈ A) (hd : d ∉ A) (parent : f a = d) :
      Across (flip A (stars f S)) a d := by
    apply Across.preserved (by simp [Across, ha, hd])
    simp [parent, best.fixed hd]
  apply (external_iff bound).mpr
  intro v constrained
  obtain ⟨w, edge, opposite⟩ := (external_iff bound).mp legal v constrained
  by_cases hv : v ∈ A
  · have hw : w ∉ A := by simpa [Across, hv] using opposite
    obtain ⟨link, dest⟩ := best.link v ⟨hv, w, edge, hw⟩
    exact ⟨f v, link, together v _ hv dest rfl⟩
  by_cases used : 0 < load A f v
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp used
    obtain ⟨mem, parent⟩ := Finset.mem_filter.mp ha
    exact ⟨a, (best.child_edge hv ha).symm, (together a v mem hv parent).symm⟩
  have hw : w ∈ A := by simpa [Across, hv] using opposite
  have dest := (best.link w ⟨hw, v, edge.symm, hv⟩).2
  have diff : f w ≠ v := by
    intro h
    exact used (Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, h⟩⟩)
  have outV : v ∉ S := fun h => used (lt_of_lt_of_le (by decide) (allowed v h hv))
  have outW : f w ∉ S := by
    intro h
    exact used (best.exchange bound hw rfl edge.symm hv diff (allowed _ h dest)).1
  exact ⟨w, edge, opposite.preserved (by simp [best.fixed hv, outV, outW])⟩

/-- A leaf with just one opposite neighbour can be flipped on its own
when its parent has another assigned child. -/
theorem Assignment.legal_leaf (ok : Assignment G A f) (bound : ∀ v, G.degree v ≤ 3)
    (legal : weaklyExternal G A) (hx : x ∈ A) (dest : f x ∉ A)
    (rich : 2 ≤ load A f (f x)) (only : ∀ c, G.Adj x c → c ∉ A → c = f x) :
    weaklyExternal G (flip A {x}) := by
  apply (external_iff bound).mpr
  intro v constrained
  by_cases vx : v = x
  · subst v
    have many : 1 < (G.neighborFinset x).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact constrained
    obtain ⟨w, hw, other⟩ := Finset.exists_mem_ne many (f x)
    have edge := (G.mem_neighborFinset x w).mp hw
    have same : w ∈ A := by
      by_contra h
      exact other (only w edge h)
    exact ⟨w, edge, by simp [Across, mem_flip, edge.ne.symm, hx, same]⟩
  obtain ⟨w, edge, opposite⟩ := (external_iff bound).mp legal v constrained
  by_cases wx : w = x
  · subst w
    have hv : v ∉ A := by simpa [Across, hx] using opposite
    have eq := only v edge.symm hv
    subst v
    obtain ⟨a, ha, other⟩ := Finset.exists_mem_ne rich x
    have inA := (Finset.mem_filter.mp ha).1
    exact ⟨a, (ok.child_edge dest ha).symm, by simp [Across, mem_flip, vx, other, dest, inA]⟩
  · exact ⟨w, edge, opposite.preserved (by simp [vx, wx])⟩

/-! ## Alternating propagation from a selected claw -/

/-- A claw can stand at `b` in an optimal assignment whose two-leaf
centres all belong to the selection `S`. This invariant implements the
alternating search without having to choose or shorten directed walks. -/
def Mobile (G : SimpleGraph V) (A S : Finset V) (b : V) : Prop :=
  b ∉ A ∧ b ∈ S ∧ ∃ g, Optimal G A g ∧ load A g b = 3 ∧
    ∀ c, c ∉ A → load A g c = 2 → c ∈ S

/-- Every opposite edge out of a child of a mobile claw leads to another
mobile centre. Moving that child is a two-edge alternating step. -/
theorem Mobile.step (mobile : Mobile G A S b) (bound : ∀ v, G.degree v ≤ 3)
    (first : G.Adj b x) (next : G.Adj x c) (outside : c ∉ A) :
    Mobile G A S c := by
  by_cases eq : b = c
  · exact eq ▸ mobile
  obtain ⟨hb, selected, g, best, claw, pairs⟩ := mobile
  have allChildren : children A g b = G.neighborFinset b := by
    apply Finset.eq_of_subset_of_card_le (best.children_subset hb)
    rw [G.card_neighborFinset_eq_degree]
    exact (bound b).trans (le_of_eq claw.symm)
  have child : x ∈ children A g b := by
    rw [allChildren]
    exact (G.mem_neighborFinset b x).mpr first
  obtain ⟨hx, parent⟩ := Finset.mem_filter.mp child
  obtain ⟨pair, g', best', claw', stable⟩ :=
    (best.exchange bound hx parent next outside eq (by omega)).2 claw
  refine ⟨outside, pairs c outside pair, g', best', claw', ?_⟩
  intro d hd count
  by_cases db : d = b
  · exact db.symm ▸ selected
  by_cases dc : d = c
  · exact dc.symm ▸ pairs c outside pair
  exact pairs d hd ((stable d db dc).symm.trans count)

noncomputable def movers (G : SimpleGraph V) (A S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (Mobile G A S)

omit [DecidableRel G.Adj] in
theorem mem_movers : b ∈ movers G A S ↔ Mobile G A S b := by
  classical
  simp [movers]

/-! ## Counting individually flippable leaves -/

omit [Fintype V] in
private theorem nat_sum_lt {p q : V → ℕ} (le : ∀ d ∈ S, p d ≤ q d)
    (lt : ∃ d ∈ S, p d < q d) : ∑ d ∈ S, p d < ∑ d ∈ S, q d := by
  have mono : ∀ T : Finset V, T ⊆ S → ∑ d ∈ T, p d ≤ ∑ d ∈ T, q d := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert d T hd ih =>
      intro sub
      rw [Finset.sum_insert hd, Finset.sum_insert hd]
      exact Nat.add_le_add (le d (sub (Finset.mem_insert_self _ _)))
        (ih ((Finset.subset_insert _ _).trans sub))
  obtain ⟨d, hd, h⟩ := lt
  rw [← Finset.sum_erase_add S p hd, ← Finset.sum_erase_add S q hd]
  have := mono _ (Finset.erase_subset d S)
  omega

def assigned (A : Finset V) (f : V → V) (H : Finset V) : Finset V :=
  A.filter (fun x => f x ∈ H)

def spare (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (f : V → V) (b : V) :
    Finset V := G.neighborFinset b \ children A f b

/-- Discard children appearing at an unassigned edge to a centre in `H`. -/
def leaves (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (f : V → V)
    (H : Finset V) : Finset V :=
  assigned A f H \ H.biUnion (spare G A f)

variable {H : Finset V}

omit [Fintype V] in
theorem assigned_card : (assigned A f H).card = ∑ b ∈ H, load A f b := by
  simpa [assigned, children, load] using
    (Finset.sum_fiberwise_eq_sum_filter A H f (fun _ => (1 : ℕ))).symm

/-- With a claw present, the centres in `H` have more than `2|H|`
children and fewer than `|H|` spare edge ends in total. -/
theorem Assignment.many_leaves (ok : Assignment G A f) (bound : ∀ v, G.degree v ≤ 3)
    (rich : ∀ b ∈ H, b ∉ A ∧ 2 ≤ load A f b)
    (claw : ∃ b ∈ H, load A f b = 3) :
    H.card + 2 ≤ (leaves G A f H).card := by
  obtain ⟨b, hb, three⟩ := claw
  have many : 2 * H.card < (assigned A f H).card := by
    have lt : (∑ _ ∈ H, (2 : ℕ)) < ∑ d ∈ H, load A f d :=
      nat_sum_lt (fun d hd => (rich d hd).2) ⟨b, hb, by omega⟩
    rw [assigned_card]
    simpa [Nat.mul_comm] using lt
  have capacity (d : V) (hd : d ∈ H) : load A f d + (spare G A f d).card ≤ 3 := by
    have sub := ok.children_subset (rich d hd).1
    have size := Finset.card_le_card sub
    rw [G.card_neighborFinset_eq_degree] at size
    rw [load, spare, Finset.card_sdiff_of_subset sub, G.card_neighborFinset_eq_degree]
    have := bound d
    omega
  have few : (H.biUnion (spare G A f)).card < H.card := by
    have lt : (∑ d ∈ H, (spare G A f d).card) < ∑ _ ∈ H, (1 : ℕ) := by
      apply nat_sum_lt
      · intro d hd
        have := capacity d hd
        have := (rich d hd).2
        omega
      · refine ⟨b, hb, ?_⟩
        have := capacity b hb
        omega
    exact Finset.card_biUnion_le.trans_lt (by simpa using lt)
  have split := Finset.card_sdiff_add_card_inter (assigned A f H) (H.biUnion (spare G A f))
  have lim := Finset.card_le_card
    (Finset.inter_subset_right (s₁ := assigned A f H) (s₂ := H.biUnion (spare G A f)))
  unfold leaves
  omega

/-- Alternating closure rules out any other opposite neighbour of a
remaining leaf, even one outside its own assigned star. -/
theorem Assignment.legal_mobile_leaf (ok : Assignment G A f) (bound : ∀ v, G.degree v ≤ 3)
    (legal : weaklyExternal G A) (allowed : ∀ b ∈ S, b ∉ A → 2 ≤ load A f b)
    (hx : x ∈ leaves G A f (movers G A S)) : weaklyExternal G (flip A {x}) := by
  obtain ⟨child, free⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨inA, parent⟩ := Finset.mem_filter.mp child
  have mobile := mem_movers.mp parent
  have edge := ok.child_edge mobile.1
    (show x ∈ children A f (f x) from Finset.mem_filter.mpr ⟨inA, rfl⟩)
  apply ok.legal_leaf bound legal inA mobile.1 (allowed _ mobile.2.1 mobile.1)
  intro c adj outside
  by_contra other
  have reached := mobile.step bound edge.symm adj outside
  apply free
  refine Finset.mem_biUnion.mpr ⟨c, mem_movers.mpr reached, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · exact (G.mem_neighborFinset c x).mpr adj.symm
  · exact fun h => other (Finset.mem_filter.mp h).2.symm

/-! ## Gain and cost, with either sign for the larger class -/

def gain (A S : Finset V) : ℤ := ∑ v ∈ S, if v ∈ A then (1 : ℤ) else -1

def imbalance (A : Finset V) : ℤ := (A.card : ℤ) - Aᶜ.card

def spend (positive : Bool) (U A : Finset V) : ℕ :=
  (U ∩ (if positive then A else Aᶜ)).card

def cost (positive : Bool) (U A S : Finset V) : ℤ :=
  if positive then -gain A (S ∩ U) else gain A (S ∩ U)

variable {positive : Bool} {k : ℕ}

omit [Fintype V] in
theorem gain_eq : gain A S = ((S ∩ A).card : ℤ) - (S \ A).card := by
  rw [gain, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff]
  simp [sub_eq_add_neg]

omit [Fintype V] in
theorem gain_card : ((flip A S).card : ℤ) + gain A S = A.card := by
  have disjoint : Disjoint (A \ S) (S \ A) := by
    apply Finset.disjoint_left.mpr
    intro v h h'
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h').1
  rw [flip, Finset.card_union_of_disjoint disjoint, gain_eq, Finset.inter_comm S A]
  have := Finset.card_sdiff_add_card_inter A S
  omega

theorem spend_reverse : spend positive U Aᶜ + spend positive U A = U.card := by
  have split := Finset.card_sdiff_add_card_inter U A
  rw [Finset.sdiff_eq_inter_compl] at split
  cases positive <;> simp [spend] <;> omega

theorem cost_card :
    (spend positive U A : ℤ) + cost positive U A S = spend positive U (flip A S) := by
  have restrict : flip (U ∩ A) (S ∩ U) = U ∩ flip A S := by
    ext v
    by_cases h : v ∈ U <;> simp [mem_flip, h]
  have localGain : gain (U ∩ A) (S ∩ U) = gain A (S ∩ U) := by
    apply Finset.sum_congr rfl
    intro v hv
    simp [(Finset.mem_inter.mp hv).2]
  have delta := gain_card (A := U ∩ A) (S := S ∩ U)
  rw [restrict, localGain] at delta
  have before := Finset.card_sdiff_add_card_inter U A
  have after := Finset.card_sdiff_add_card_inter U (flip A S)
  rw [Finset.sdiff_eq_inter_compl] at before after
  cases positive <;> simp [spend, cost] <;> omega

theorem gain_stars_inter :
    gain A (stars f S ∩ U) = ∑ b ∈ S, gain A (stars f {b} ∩ U) := by
  have allStars : stars f S ∩ U = U.filter (fun v => f v ∈ S) := by
    ext v
    simp [and_comm]
  have single (b : V) : stars f {b} ∩ U = U.filter (fun v => f v = b) := by
    ext v
    simp [and_comm]
  rw [allStars, gain, ← Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  rw [single, gain]

theorem cost_stars :
    cost positive U A (stars f S) = ∑ b ∈ S, cost positive U A (stars f {b}) := by
  cases positive <;> simp only [cost, Bool.false_eq_true, ↓reduceIte, Finset.sum_neg_distrib]
    <;> rw [gain_stars_inter]

def starGain (A : Finset V) (f : V → V) (b : V) : ℤ := gain A (stars f {b})

theorem gain_stars : gain A (stars f S) = ∑ b ∈ S, starGain A f b := by
  simpa [starGain] using gain_stars_inter (A := A) (f := f) (S := S) (U := Finset.univ)

theorem total_gain : ∑ b, starGain A f b = imbalance A := by
  have allStars : stars f Finset.univ = Finset.univ := by ext; simp
  rw [← gain_stars, allStars, gain_eq]
  simp [imbalance, Finset.sdiff_eq_inter_compl]

omit [DecidableRel G.Adj] in
theorem Assignment.outer_gain (ok : Assignment G A f) (hb : b ∉ A) :
    starGain A f b = (load A f b : ℤ) - 1 := by
  have kids : stars f {b} ∩ A = children A f b := by
    ext v
    simp [children, and_comm]
  have root : stars f {b} \ A = {b} := by
    ext v
    by_cases hv : v ∈ A
    · have ne : v ≠ b := fun h => hb (h ▸ hv)
      simp [hv, ne]
    · simp [hv, ok.fixed hv]
  rw [starGain, gain_eq, kids, root, Finset.card_singleton, load]
  rfl

omit [DecidableRel G.Adj] in
theorem Assignment.inner_gain (ok : Assignment G A f) (hb : b ∈ A) : starGain A f b ≤ 1 := by
  have sub : stars f {b} ∩ A ⊆ {b} := by
    intro v hv
    have parent := Finset.mem_singleton.mp (mem_stars.mp (Finset.mem_inter.mp hv).1)
    have fixed := ok.in_class (show f v ∈ A by rw [parent]; exact hb)
    exact Finset.mem_singleton.mpr (fixed.symm.trans parent)
  have size := Finset.card_le_card sub
  rw [Finset.card_singleton] at size
  rw [starGain, gain_eq]
  omega

theorem Assignment.star_bound (ok : Assignment G A f) (bound : ∀ v, G.degree v ≤ 3)
    (b : V) : starGain A f b ≤ 2 := by
  by_cases hb : b ∈ A
  · exact (ok.inner_gain hb).trans (by decide)
  rw [ok.outer_gain hb]
  have := ok.load_le bound hb
  omega

omit [DecidableRel G.Adj] in
theorem Assignment.claw (ok : Assignment G A f) (two : starGain A f b = 2) :
    b ∉ A ∧ load A f b = 3 := by
  have outside : b ∉ A := by
    intro hb
    have := ok.inner_gain hb
    omega
  rw [ok.outer_gain outside] at two
  exact ⟨outside, by omega⟩

omit [DecidableRel G.Adj] in
theorem Assignment.allowed (ok : Assignment G A f) (pos : ∀ b ∈ S, 1 ≤ starGain A f b) :
    ∀ b ∈ S, b ∉ A → 2 ≤ load A f b := by
  intro b hb outside
  have h := pos b hb
  rw [ok.outer_gain outside] at h
  omega

/-! ## Choose unit gains before claws -/

omit [Fintype V] in
private theorem int_sum_le {p q : V → ℤ} (le : ∀ d ∈ S, p d ≤ q d) :
    ∑ d ∈ S, p d ≤ ∑ d ∈ S, q d := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert d T hd ih =>
    rw [Finset.sum_insert hd, Finset.sum_insert hd]
    have := le d (Finset.mem_insert_self _ _)
    have := ih (fun a ha => le a (Finset.mem_insert_of_mem ha))
    omega

omit [Fintype V] in
private theorem extend_sum {p : V → ℤ} (sub : H ⊆ S)
    (free : ∀ b ∈ S, b ∉ H → 0 ≤ p b) : ∑ b ∈ H, p b ≤ ∑ b ∈ S, p b := by
  have extra : (∑ _ ∈ S \ H, (0 : ℤ)) ≤ ∑ b ∈ S \ H, p b := by
    apply int_sum_le
    intro b hb
    exact free b (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hb).2
  rw [Finset.sum_const_zero] at extra
  have := Finset.sum_sdiff (f := p) sub
  omega

omit [DecidableEq V] in
private theorem positive_gains (w : V → ℤ) (limit : ∀ b, w b ≤ 2) :
    (∑ b, w b) ≤ ((Finset.univ.filter (fun b => w b = 1)).card : ℤ) +
      2 * (Finset.univ.filter (fun b => w b = 2)).card := by
  have le : (∑ b, w b) ≤ ∑ b, ((if w b = 1 then 1 else 0) +
      (if w b = 2 then 2 else 0) : ℤ) := by
    classical
    apply int_sum_le
    intro b _
    have := limit b
    split <;> split <;> omega
  rw [Finset.sum_add_distrib,
    ← Finset.sum_filter (fun b => w b = 1) (fun _ => (1 : ℤ)),
    ← Finset.sum_filter (fun b => w b = 2) (fun _ => (2 : ℤ)),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at le
  omega

/-- If unit gains suffice, take exactly `t - 1` of them. Otherwise
take all of them and as many claws as fit up to `t`. -/
theorem select_stars (w : V → ℤ) {t : ℤ} (limit : ∀ b, w b ≤ 2)
    (total : ∑ b, w b = t) (large : 2 ≤ t) :
    ∃ S : Finset V, (∀ b ∈ S, 1 ≤ w b) ∧
      (((∀ b ∈ S, w b = 1) ∧ (∑ b ∈ S, w b) = t - 1) ∨
        ((∀ b, w b = 1 → b ∈ S) ∧ (∃ b ∈ S, w b = 2) ∧
          t - 1 ≤ (∑ b ∈ S, w b) ∧ (∑ b ∈ S, w b) ≤ t)) := by
  let ones := Finset.univ.filter (fun b => w b = 1)
  let twos := Finset.univ.filter (fun b => w b = 2)
  have enough : t ≤ (ones.card : ℤ) + 2 * twos.card := total ▸ positive_gains w limit
  have unit : ∀ b ∈ ones, w b = 1 := fun _ h => (Finset.mem_filter.mp h).2
  by_cases many : t - 1 ≤ (ones.card : ℤ)
  · obtain ⟨S, sub, count⟩ := Finset.exists_subset_card_eq
      (show (t - 1).toNat ≤ ones.card by omega)
    have allOne : ∀ b ∈ S, w b = 1 := fun b h => unit b (sub h)
    refine ⟨S, fun b h => (allOne b h).symm.le, .inl ⟨allOne, ?_⟩⟩
    rw [Finset.sum_eq_card_nsmul allOne, nsmul_eq_mul]
    omega
  · obtain ⟨C, sub, count⟩ := Finset.exists_subset_card_eq
      (show ((t - (ones.card : ℤ)) / 2).toNat ≤ twos.card by omega)
    have two : ∀ b ∈ C, w b = 2 := fun _ h => (Finset.mem_filter.mp (sub h)).2
    have disjoint : Disjoint ones C := by
      apply Finset.disjoint_left.mpr
      intro b h h'
      have := unit b h
      have := two b h'
      omega
    have sum : (∑ b ∈ ones ∪ C, w b) = (ones.card : ℤ) + 2 * C.card := by
      rw [Finset.sum_union disjoint, Finset.sum_eq_card_nsmul unit, Finset.sum_eq_card_nsmul two,
        nsmul_eq_mul, nsmul_eq_mul]
      omega
    refine ⟨ones ∪ C, ?_, .inr ⟨?_, ?_, by omega, by omega⟩⟩
    · intro b hb
      rcases Finset.mem_union.mp hb with h | h
      · exact (unit b h).symm.le
      · rw [two b h]
        decide
    · intro b h
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
      exact ⟨b, Finset.mem_union_right _ hb, two b hb⟩

/-! ## Restrictions imposed by a missing inward size -/

/-- `A` minimizes expenditure among legal classes of its size. -/
structure Gap (G : SimpleGraph V) [DecidableRel G.Adj] (positive : Bool)
    (U A : Finset V) (k : ℕ) : Prop where
  legal : weaklyExternal G A
  fits : spend positive U A ≤ k
  eligible : U.card / 2 ≤ k
  large : 2 ≤ imbalance A
  minimal : ∀ B, weaklyExternal G B → B.card = A.card →
    spend positive U A ≤ spend positive U B
  missing : ∀ B, weaklyExternal G B → B.card + 1 = A.card → k < spend positive U B

theorem Gap.overrun (gap : Gap G positive U A k) (legal : weaklyExternal G (flip A S))
    (one : gain A S = 1) :
    (k : ℤ) < (spend positive U A : ℤ) + cost positive U A S := by
  rw [cost_card]
  have size := gain_card (A := A) (S := S)
  have := gap.missing _ legal (by omega)
  omega

theorem Gap.before_end (gap : Gap G positive U A k) (legal : weaklyExternal G (flip A S))
    (amount : gain A S = imbalance A - 1)
    (over : (k : ℤ) < (spend positive U A : ℤ) + cost positive U A S) : False := by
  rw [cost_card] at over
  unfold imbalance at amount
  have size := gain_card (A := A) (S := S)
  have oldSize := Finset.card_compl_add_card A
  have newSize := Finset.card_compl_add_card (flip A S)
  have missed := gap.missing _ (reverse_external legal) (by omega)
  have costs := spend_reverse (positive := positive) (U := U) (A := flip A S)
  have := gap.eligible
  omega

theorem Gap.at_end (gap : Gap G positive U A k) (legal : weaklyExternal G (flip A S))
    (amount : gain A S = imbalance A) (tight : spend positive U A = k)
    (expensive : 2 ≤ cost positive U A S) : False := by
  unfold imbalance at amount
  have size := gain_card (A := A) (S := S)
  have oldSize := Finset.card_compl_add_card A
  have newSize := Finset.card_compl_add_card (flip A S)
  have minCost := gap.minimal _ (reverse_external legal) (by omega)
  have costs := spend_reverse (positive := positive) (U := U) (A := flip A S)
  have change := cost_card (positive := positive) (U := U) (A := A) (S := S)
  have := gap.eligible
  omega

theorem Gap.leaf (gap : Gap G positive U A k) (hx : x ∈ A)
    (legal : weaklyExternal G (flip A {x})) :
    positive = false ∧ x ∈ U ∧ spend positive U A = k := by
  have over := gap.overrun legal (by simp [gain, hx])
  have fits := gap.fits
  by_cases inside : x ∈ U
  · rw [cost, Finset.singleton_inter_of_mem inside, gain, Finset.sum_singleton,
      ite_eq_left hx] at over
    cases positive <;> simp [inside] at over ⊢ <;> omega
  · rw [cost, Finset.singleton_inter_of_notMem inside, gain, Finset.sum_empty] at over
    simp at over
    omega

/-! ## The cost of the selected stars -/

theorem Gap.unit_overrun (gap : Gap G positive U A k) (bound : ∀ v, G.degree v ≤ 3)
    (best : Optimal G A f) (one : starGain A f b = 1) :
    (k : ℤ) < (spend positive U A : ℤ) + cost positive U A (stars f {b}) := by
  apply gap.overrun _ one
  apply best.legal_stars bound gap.legal
  apply best.allowed
  intro d hd
  rw [Finset.mem_singleton.mp hd, one]

theorem Gap.extend_cost (gap : Gap G positive U A k) (bound : ∀ v, G.degree v ≤ 3)
    (best : Optimal G A f) (sub : H ⊆ S)
    (units : ∀ b ∈ S, b ∉ H → starGain A f b = 1) :
    cost positive U A (stars f H) ≤ cost positive U A (stars f S) := by
  rw [cost_stars, cost_stars]
  apply extend_sum sub
  intro d hd outside
  have := gap.unit_overrun bound best (units d hd outside)
  have := gap.fits
  omega

/-- All the separately flippable leaves must be negative and in `U`.
The only vertices in these stars that can offset their cost are the
centres, of which there are at least two fewer. -/
theorem Gap.mover_cost (gap : Gap G positive U A k) (bound : ∀ v, G.degree v ≤ 3)
    (best : Optimal G A f) (pos : ∀ b ∈ S, 1 ≤ starGain A f b)
    (claw : ∃ b ∈ movers G A S, load A f b = 3) :
    spend positive U A = k ∧ 2 ≤ cost positive U A (stars f (movers G A S)) := by
  let H := movers G A S
  let L := leaves G A f H
  have allowed := best.allowed pos
  have rich : ∀ b ∈ H, b ∉ A ∧ 2 ≤ load A f b := by
    intro d hd
    have mobile := mem_movers.mp hd
    exact ⟨mobile.1, allowed d mobile.2.1 mobile.1⟩
  have many : H.card + 2 ≤ L.card := best.many_leaves bound rich claw
  have childrenIn (x : V) (hx : x ∈ L) : x ∈ A ∧ f x ∈ H :=
    Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1
  have paid (x : V) (hx : x ∈ L) :
      positive = false ∧ x ∈ U ∧ spend positive U A = k :=
    gap.leaf (childrenIn x hx).1 (best.legal_mobile_leaf bound gap.legal allowed hx)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
  obtain ⟨negative, _, tight⟩ := paid x hx
  have adds : L ⊆ (stars f H ∩ U) ∩ A := by
    intro v hv
    obtain ⟨inA, parent⟩ := childrenIn v hv
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨mem_stars.mpr parent, (paid v hv).2.1⟩, inA⟩
  have removes : (stars f H ∩ U) \ A ⊆ H := by
    intro v hv
    obtain ⟨selected, outside⟩ := Finset.mem_sdiff.mp hv
    have parent := mem_stars.mp (Finset.mem_inter.mp selected).1
    exact best.fixed outside ▸ parent
  refine ⟨tight, ?_⟩
  change 2 ≤ cost positive U A (stars f H)
  simp only [cost, negative, Bool.false_eq_true, ↓reduceIte, gain_eq]
  have := Finset.card_le_card adds
  have := Finset.card_le_card removes
  omega

theorem Gap.claw_cost (gap : Gap G positive U A k) (bound : ∀ v, G.degree v ≤ 3)
    (best : Optimal G A f) (pos : ∀ b ∈ S, 1 ≤ starGain A f b)
    (units : ∀ b, starGain A f b = 1 → b ∈ S) (claw : ∃ b ∈ S, starGain A f b = 2) :
    spend positive U A = k ∧ 2 ≤ cost positive U A (stars f S) := by
  have pairs : ∀ d, d ∉ A → load A f d = 2 → d ∈ S := by
    intro d hd pair
    apply units
    rw [best.outer_gain hd, pair]
    decide
  have included (b : V) (hb : b ∈ S) (two : starGain A f b = 2) :
      b ∈ movers G A S ∧ load A f b = 3 := by
    obtain ⟨outside, three⟩ := best.claw two
    exact ⟨mem_movers.mpr ⟨outside, hb, f, best, three, pairs⟩, three⟩
  obtain ⟨b, hb, two⟩ := claw
  obtain ⟨tight, expensive⟩ := gap.mover_cost bound best pos ⟨b, included b hb two⟩
  have sub : movers G A S ⊆ S := fun _ hd => (mem_movers.mp hd).2.1
  refine ⟨tight, expensive.trans (gap.extend_cost bound best sub ?_)⟩
  intro d hd outside
  have notTwo : starGain A f d ≠ 2 := fun h => outside (included d hd h).1
  have := best.star_bound bound d
  have := pos d hd
  omega

theorem Gap.impossible (gap : Gap G positive U A k) (bound : ∀ v, G.degree v ≤ 3) : False := by
  obtain ⟨f, best⟩ := exists_optimal G A
  obtain ⟨S, pos, selection⟩ :=
    select_stars (starGain A f) (best.star_bound bound) total_gain gap.large
  have legal := best.legal_stars bound gap.legal (best.allowed pos)
  rcases selection with ⟨units, amount⟩ | ⟨units, claw, lower, upper⟩
  · have nonempty : S.Nonempty := by
      by_contra empty
      rw [Finset.not_nonempty_iff_eq_empty.mp empty, Finset.sum_empty] at amount
      have := gap.large
      omega
    obtain ⟨b, hb⟩ := nonempty
    have over := gap.unit_overrun bound best (units b hb)
    have more := gap.extend_cost bound best (Finset.singleton_subset_iff.mpr hb)
      (fun d hd _ => units d hd)
    exact gap.before_end legal (gain_stars.trans amount) (by omega)
  · obtain ⟨tight, expensive⟩ := gap.claw_cost bound best pos units claw
    rw [← gain_stars] at lower upper
    by_cases exactSize : gain A (stars f S) = imbalance A
    · exact gap.at_end legal exactSize tight expensive
    · exact gap.before_end legal (by omega) (by omega)

/-! ## The inward step and the interval -/

/-- Reduce the larger class by one, regardless of which sign it has.
The new colouring need not differ in only one vertex. -/
theorem inward (bound : ∀ v, G.degree v ≤ 3) (eligible : U.card / 2 ≤ k)
    (legal : weaklyExternal G A) (fits : spend positive U A ≤ k)
    (large : Aᶜ.card + 2 ≤ A.card) :
    ∃ B, weaklyExternal G B ∧ B.card + 1 = A.card ∧ spend positive U B ≤ k := by
  classical
  let candidates := Finset.univ.filter (fun B : Finset V => weaklyExternal G B ∧ B.card = A.card)
  have mem (B : Finset V) : B ∈ candidates ↔ weaklyExternal G B ∧ B.card = A.card := by
    simp [candidates]
  have original := (mem A).mpr ⟨legal, rfl⟩
  obtain ⟨B, hB, best⟩ :=
    Finset.exists_min_image candidates (spend positive U) ⟨A, original⟩
  obtain ⟨valid, same⟩ := (mem B).mp hB
  by_contra missing
  have gap : Gap G positive U B k := by
    refine ⟨valid, (best A original).trans fits, eligible, ?_, ?_, ?_⟩
    · unfold imbalance
      have := Finset.card_compl_add_card A
      have := Finset.card_compl_add_card B
      omega
    · intro C ok count
      exact best C ((mem C).mpr ⟨ok, count.trans same⟩)
    · intro C ok count
      exact Nat.lt_of_not_ge fun paid => missing ⟨C, ok, count.trans same, paid⟩
  exact gap.impossible bound

theorem step_up (bound : ∀ v, G.degree v ≤ 3) (eligible : U.card / 2 ≤ k)
    (s : ℕ) (realized : attainable (weaklyExternal G) U k s) (small : 2 * s + 2 ≤ Fintype.card V) :
    attainable (weaklyExternal G) U k (s + 1) := by
  obtain ⟨P, legal, size, fits⟩ := realized
  have paid : spend false U Pᶜ ≤ k := by simpa [spend] using fits
  have sizeP := Finset.card_compl_add_card P
  have large : Pᶜᶜ.card + 2 ≤ Pᶜ.card := by rw [compl_compl]; omega
  obtain ⟨B, ok, count, spendB⟩ := inward bound eligible (reverse_external legal) paid large
  have := Finset.card_compl_add_card B
  exact ⟨Bᶜ, reverse_external ok, by omega, spendB⟩

theorem step_down (bound : ∀ v, G.degree v ≤ 3) (eligible : U.card / 2 ≤ k)
    (s : ℕ) (realized : attainable (weaklyExternal G) U k s) (big : Fintype.card V + 2 ≤ 2 * s) :
    attainable (weaklyExternal G) U k (s - 1) := by
  obtain ⟨P, legal, size, fits⟩ := realized
  have paid : spend true U P ≤ k := fits
  have := Finset.card_compl_add_card P
  obtain ⟨B, ok, count, spendB⟩ := inward bound eligible legal paid (by omega)
  exact ⟨B, ok, by omega, spendB⟩

end Subcubic

/-- Theorem 4: every eligible quota gives a nonempty interval of positive
class sizes in a finite simple graph of maximum degree at most three. -/
theorem subcubic_all_quotas {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bound : ∀ v, G.degree v ≤ 3) :
    allQuotas (weaklyExternal G) := by
  intro U k eligible
  exact Subcubic.interval_of_inward (n := Fintype.card V)
    (Subcubic.quota_nonempty bound eligible) (Subcubic.step_up bound eligible)
    (Subcubic.step_down bound eligible)

#print axioms subcubic_all_quotas

end Sidep.Quota
