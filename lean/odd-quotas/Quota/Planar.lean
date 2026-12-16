module

public import Quota.Prism
public import Mathlib.Topology.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A plane drawing of the graph in Theorem 3. Position the blocks four
units apart. Draw both rings horizontally except for their closing
edges, which are parabolic arcs outside the strip `0 ≤ y ≤ 6`.
All coordinates and intersections below are over the real numbers.
-/

@[expose] public section

noncomputable section

namespace Sidep.Quota

/-- A drawing in the real plane. `Path` supplies continuity on `[0,1]`
and the two endpoint equations. Each path embeds that interval, and
reversing an edge reverses its parametrisation. The last two conditions
give exact incidences, including for edges that share a vertex. -/
structure PlaneDrawing {V : Type*} (graph : SimpleGraph V) where
  position : V → ℝ × ℝ
  distinct : Function.Injective position
  path : ∀ {u v}, graph.Adj u v → Path (position u) (position v)
  simple : ∀ {u v} (edge : graph.Adj u v), Topology.IsClosedEmbedding (path edge)
  reverse : ∀ {u v} (edge : graph.Adj u v), path edge.symm = (path edge).symm
  incidence : ∀ {u v} (edge : graph.Adj u v) (w : V),
    position w ∈ Set.range (path edge) ↔ w ∈ ({u, v} : Set V)
  intersection : ∀ {u v a b} (edge : graph.Adj u v) (other : graph.Adj a b),
    s(u, v) ≠ s(a, b) → Set.range (path edge) ∩ Set.range (path other) =
      position '' (({u, v} : Set V) ∩ {a, b})

def Planar {V : Type*} (graph : SimpleGraph V) : Prop := Nonempty (PlaneDrawing graph)

namespace Prism

variable {r : ℕ}

def centre (i : Fin r) : ℝ := 4 * (i.val : ℝ)

def offset (kind : Kind) (tag : Bool) : ℝ :=
  if kind = .hub then (if tag then 1 else -1) else 0

def height (kind : Kind) (tag : Bool) : ℝ :=
  match kind with
  | .hub => 3
  | .leaf => if tag then 4 else 2
  | .terminal => if tag then 6 else 0

/-- Hubs at `(4i ± 1, 3)` face four points at heights `0, 2, 4, 6` on `x = 4i`. -/
def position (v : Vertex r) : ℝ × ℝ :=
  (centre v.1 + offset v.2.1 v.2.2, height v.2.1 v.2.2)

private theorem spacing {i j : Fin r} (less : i.val < j.val) : centre i + 4 ≤ centre j := by
  have step : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt less
  unfold centre
  linarith

private theorem index_lt {i j : Fin r} (less : centre i < centre j) : i.val < j.val := by
  unfold centre at less
  have : (i.val : ℝ) < (j.val : ℝ) := by linarith
  exact_mod_cast this

private theorem strip_unique {i j : Fin r} {x : ℝ}
    (left : centre i - 1 ≤ x ∧ x ≤ centre i + 1)
    (right : centre j - 1 ≤ x ∧ x ≤ centre j + 1) : i = j := by
  rcases lt_trichotomy i.val j.val with less | same | greater
  · exfalso
    linarith [spacing less]
  · exact Fin.ext same
  · exfalso
    linarith [spacing greater]

private theorem offset_cases (kind : Kind) (tag : Bool) :
    offset kind tag = -1 ∨ offset kind tag = 0 ∨ offset kind tag = 1 := by
  cases kind <;> cases tag <;> norm_num [offset]

private theorem position_strip (v : Vertex r) :
    centre v.1 - 1 ≤ (position v).1 ∧ (position v).1 ≤ centre v.1 + 1 := by
  simp only [position]
  rcases offset_cases v.2.1 v.2.2 with h | h | h <;> constructor <;> linarith

private theorem height_bounds (kind : Kind) (tag : Bool) :
    0 ≤ height kind tag ∧ height kind tag ≤ 6 := by
  cases kind <;> cases tag <;> norm_num [height]

private theorem boundary_vertex (v : Vertex r)
    (onRing : (position v).2 = 0 ∨ (position v).2 = 6) : (position v).1 = centre v.1 := by
  revert onRing
  rcases v with ⟨i, kind, tag⟩
  cases kind <;> cases tag <;> norm_num [position, height, offset]

private theorem same_role {kind other : Kind} {tag bit : Bool}
    (horizontal : offset kind tag = offset other bit)
    (vertical : height kind tag = height other bit) : kind = other ∧ tag = bit := by
  revert horizontal vertical
  cases kind <;> cases other <;> cases tag <;> cases bit <;> norm_num [height, offset]

private theorem same_index {u v : Vertex r} (same : (position u).1 = (position v).1) :
    u.1 = v.1 := by
  apply strip_unique (position_strip u)
  rw [same]
  exact position_strip v

theorem position_injective (r : ℕ) : Function.Injective (position (r := r)) := by
  rintro ⟨i, kind, tag⟩ ⟨j, other, bit⟩ same
  have horizontal := congrArg Prod.fst same
  have vertical := congrArg Prod.snd same
  have indices : i = j := same_index horizontal
  subst j
  simp only [position, add_right_inj] at horizontal vertical
  obtain ⟨rfl, rfl⟩ := same_role horizontal vertical
  rfl

theorem edge_horizontal_ne {u v : Vertex r} (edge : (graph r).Adj u v) :
    (position u).1 ≠ (position v).1 := by
  intro same
  have index := same_index same
  rcases (adj_iff u v).mp edge with ⟨_, sides⟩ | ⟨_, _, _, different, _⟩
  · rcases sides with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · cases tag : u.2.2 <;> norm_num [position, offset, index, hu, hv, tag] at same
    · cases tag : v.2.2 <;> norm_num [position, offset, index, hu, hv, tag] at same
  · exact different index

/-- Among adjacent pairs only the wrap-around steps skip a block.
Their signed vertical displacement at time `t` is `±4t(1-t)`. -/
def bend (u v : Vertex r) : ℝ :=
  if u.1.val + 1 < v.1.val ∨ v.1.val + 1 < u.1.val then
    if u.2.2 = true ∧ v.2.2 = true then 4 else -4
  else 0

def curve (u v : Vertex r) (t : ℝ) : ℝ × ℝ :=
  ((position u).1 + ((position v).1 - (position u).1) * t,
   (position u).2 + ((position v).2 - (position u).2) * t + bend u v * (t * (1 - t)))

def arc (u v : Vertex r) : Path (position u) (position v) where
  toFun t := curve u v t
  continuous_toFun := by unfold curve; fun_prop
  source' := by simp [curve]
  target' := by simp [curve]

theorem curve_reverse (u v : Vertex r) (t : ℝ) : curve v u t = curve u v (1 - t) := by
  have symmetric : bend v u = bend u v := by simp only [bend, or_comm, and_comm]
  apply Prod.ext <;> simp only [curve, symmetric] <;> ring

theorem arc_reverse (u v : Vertex r) : arc v u = (arc u v).symm := by
  apply Path.ext
  funext t
  exact curve_reverse u v t

theorem arc_injective {u v : Vertex r} (edge : (graph r).Adj u v) :
    Function.Injective (arc u v) := by
  intro t s same
  change curve u v t = curve u v s at same
  have horizontal := congrArg Prod.fst same
  simp only [curve, add_right_inj] at horizontal
  exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr (edge_horizontal_ne edge).symm) horizontal)

theorem arc_embedding {u v : Vertex r} (edge : (graph r).Adj u v) :
    Topology.IsClosedEmbedding (arc u v) :=
  (arc u v).continuous.isClosedEmbedding (arc_injective edge)

/-! ## Locating the interior of each arc

There are three disjoint height ranges: the open strip for the block
segments, the two boundary lines for successive terminals and the
exterior for the closing edges. Within each range the point determines
the undirected edge. The auxiliary conditions need only bound the image;
the final intersection theorem is about the actual paths.
-/

private def Spoke (p : ℝ × ℝ) (i : Fin r) (side : Bool) (kind : Kind) (tag : Bool) : Prop :=
  kind ≠ .hub ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    p.1 = centre i + (if side then 1 - t else t - 1) ∧
    p.2 = 3 + (height kind tag - 3) * t

private def Rail (p : ℝ × ℝ) (i j : Fin r) (tag : Bool) : Prop :=
  i.val + 1 = j.val ∧ centre i < p.1 ∧ p.1 < centre j ∧ p.2 = height .terminal tag

private def Closing (p : ℝ × ℝ) (i j : Fin r) (tag : Bool) : Prop :=
  i.val + 1 = r ∧ j.val = 0 ∧ (if tag then 6 < p.2 else p.2 < 0)

private inductive Inside (p : ℝ × ℝ) : Sym2 (Vertex r) → Prop where
  | spoke {i : Fin r} {side kind tag} : Spoke p i side kind tag →
      Inside p s((i, .hub, side), (i, kind, tag))
  | rail {i j : Fin r} {tag} : Rail p i j tag →
      Inside p s((i, .terminal, tag), (j, .terminal, tag))
  | closing {i j : Fin r} {tag} : Closing p i j tag →
      Inside p s((i, .terminal, tag), (j, .terminal, tag))

variable {p : ℝ × ℝ} {i j m n : Fin r} {side otherSide tag bit : Bool} {kind other : Kind}

private theorem Spoke.strip (h : Spoke p i side kind tag) :
    centre i - 1 ≤ p.1 ∧ p.1 ≤ centre i + 1 := by
  obtain ⟨_, t, lo, hi, horizontal, _⟩ := h
  split at horizontal <;> constructor <;> linarith

private theorem Spoke.band (h : Spoke p i side kind tag) : 0 < p.2 ∧ p.2 < 6 := by
  obtain ⟨_, t, lo, hi, _, vertical⟩ := h
  have lower := mul_nonneg (height_bounds kind tag).1 lo.le
  have upper := mul_nonneg (sub_nonneg.mpr (height_bounds kind tag).2) lo.le
  constructor <;> linarith

private theorem Spoke.no_vertex {w : Vertex r} (h : Spoke (position w) i side kind tag) :
    False := by
  have index := strip_unique h.strip (position_strip w)
  obtain ⟨_, t, lo, hi, horizontal, _⟩ := h
  rw [index] at horizontal
  simp only [position] at horizontal
  rcases offset_cases w.2.1 w.2.2 with off | off | off <;> split at horizontal <;> linarith

-- In a single block the horizontal coordinate recovers the hub and
-- the parameter, then the vertical coordinate recovers the other end.
private theorem Spoke.unique (a : Spoke p i side kind tag) (b : Spoke p j otherSide other bit) :
    s((i, Kind.hub, side), (i, kind, tag)) = s((j, Kind.hub, otherSide), (j, other, bit)) := by
  have index := strip_unique a.strip b.strip
  subst j
  obtain ⟨left, t, lo, hi, x, y⟩ := a
  obtain ⟨right, s, low, high, x', y'⟩ := b
  have same : side = otherSide ∧ t = s := by
    cases side <;> cases otherSide <;> simp at x x' ⊢ <;> linarith
  obtain ⟨rfl, rfl⟩ := same
  have slopes := mul_right_cancel₀ lo.ne' (add_left_cancel (y.symm.trans y'))
  have vertical : height kind tag = height other bit := by linarith only [slopes]
  obtain ⟨rfl, rfl⟩ := same_role (by simp [offset, left, right]) vertical
  rfl

private theorem Rail.boundary (h : Rail p i j tag) : p.2 = 0 ∨ p.2 = 6 := by
  rw [h.2.2.2]
  cases tag <;> simp [height]

private theorem Rail.no_vertex {w : Vertex r} (h : Rail (position w) i j tag) : False := by
  have x := boundary_vertex w h.boundary
  obtain ⟨step, lo, hi, _⟩ := h
  rw [x] at lo hi
  have left := index_lt lo
  have right := index_lt hi
  omega

private theorem Rail.unique (a : Rail p i j tag) (b : Rail p m n bit) :
    s((i, Kind.terminal, tag), (j, Kind.terminal, tag)) =
      s((m, Kind.terminal, bit), (n, Kind.terminal, bit)) := by
  obtain ⟨step, lo, hi, y⟩ := a
  obtain ⟨step', low, high, y'⟩ := b
  have left := index_lt (lo.trans high)
  have right := index_lt (low.trans hi)
  have first : i = m := Fin.ext (by omega)
  have second : j = n := Fin.ext (by omega)
  have tags := (same_role (by simp [offset]) (y.symm.trans y')).2
  rw [first, second, tags]

private theorem Closing.outside (h : Closing p i j tag) : p.2 < 0 ∨ 6 < p.2 := by
  have outside := h.2.2
  split at outside
  · exact Or.inr outside
  · exact Or.inl outside

private theorem Closing.unique (a : Closing p i j tag) (b : Closing p m n bit) :
    s((i, Kind.terminal, tag), (j, Kind.terminal, tag)) =
      s((m, Kind.terminal, bit), (n, Kind.terminal, bit)) := by
  obtain ⟨last, zero, y⟩ := a
  obtain ⟨last', zero', y'⟩ := b
  have first : i = m := Fin.ext (by omega)
  have second : j = n := Fin.ext (by omega)
  have tags : tag = bit := by
    cases tag <;> cases bit <;> simp at y y' ⊢ <;> linarith
  rw [first, second, tags]

private theorem Inside.no_vertex {w : Vertex r} {edge : Sym2 (Vertex r)}
    (h : Inside (position w) edge) : False := by
  cases h with
  | spoke a => exact a.no_vertex
  | rail a => exact a.no_vertex
  | closing a =>
    have bounds : 0 ≤ (position w).2 ∧ (position w).2 ≤ 6 := height_bounds _ _
    rcases a.outside with low | high <;> linarith

private theorem Inside.unique {e f : Sym2 (Vertex r)} (a : Inside p e) (b : Inside p f) :
    e = f := by
  cases a with
  | spoke a =>
    have band := a.band
    cases b with
    | spoke b => exact a.unique b
    | rail b => rcases b.boundary with low | high <;> exfalso <;> linarith
    | closing b => rcases b.outside with low | high <;> exfalso <;> linarith
  | rail a =>
    cases b with
    | spoke b => rcases a.boundary with low | high <;> exfalso <;> linarith [b.band]
    | rail b => exact a.unique b
    | closing b =>
      rcases a.boundary with low | high <;> rcases b.outside with below | above <;>
        exfalso <;> linarith
  | closing a =>
    cases b with
    | spoke b => rcases a.outside with low | high <;> exfalso <;> linarith [b.band]
    | rail b =>
      rcases a.outside with below | above <;> rcases b.boundary with low | high <;>
        exfalso <;> linarith
    | closing b => exact a.unique b

/-! ## From the parametrisation to the drawing -/

private theorem spoke_location (i : Fin r) (side : Bool) (kind : Kind) (tag : Bool)
    (nonhub : kind ≠ .hub) (t : ℝ) (lo : 0 < t) (hi : t < 1) :
    Inside (curve (i, .hub, side) (i, kind, tag) t) s((i, .hub, side), (i, kind, tag)) := by
  apply Inside.spoke
  refine ⟨nonhub, t, lo, hi, ?_, ?_⟩
  · cases side <;> simp [curve, position, offset, nonhub] <;> ring
  · simp [curve, position, height, bend]

private theorem ring_location (hr : 4 ≤ r) (i j : Fin r) (tag : Bool)
    (step : nextIndex i = j) (t : ℝ) (lo : 0 < t) (hi : t < 1) :
    Inside (curve (i, .terminal, tag) (j, .terminal, tag) t)
      s((i, .terminal, tag), (j, .terminal, tag)) := by
  rcases (nextIndex_eq_iff i j).mp step with consecutive | ⟨last, first⟩
  · have advance : centre j = centre i + 4 := by
      unfold centre
      rw [← consecutive, Nat.cast_add, Nat.cast_one]
      ring
    have flat : ¬ (i.val + 1 < j.val ∨ j.val + 1 < i.val) := by omega
    apply Inside.rail
    refine ⟨consecutive, ?_, ?_, ?_⟩
    · simp [curve, position, offset, advance]
      linarith
    · simp [curve, position, offset, advance]
      linarith
    · simp [curve, position, bend, flat]
  · have jump : i.val + 1 < j.val ∨ j.val + 1 < i.val := by omega
    have bulge := mul_pos lo (sub_pos.mpr hi)
    apply Inside.closing
    refine ⟨last, first, ?_⟩
    cases tag <;> simp [curve, position, height, bend, jump] <;> linarith

private theorem interior_point (hr : 4 ≤ r) {u v : Vertex r} (edge : (graph r).Adj u v)
    (t : ℝ) (lo : 0 < t) (hi : t < 1) : Inside (curve u v t) s(u, v) := by
  rcases u with ⟨i, kind, tag⟩
  rcases v with ⟨j, other, bit⟩
  simp only [adj_iff] at edge
  rcases edge with ⟨same, sides⟩ | ⟨left, right, sameTag, _, step⟩
  · subst j
    rcases sides with ⟨rfl, nonhub⟩ | ⟨rfl, nonhub⟩
    · exact spoke_location i tag other bit nonhub t lo hi
    · rw [curve_reverse, Sym2.eq_swap]
      exact spoke_location i bit kind tag nonhub (1 - t) (by linarith) (by linarith)
  · subst kind other bit
    rcases step with forward | backward
    · exact ring_location hr i j tag forward t lo hi
    · rw [curve_reverse, Sym2.eq_swap]
      exact ring_location hr j i tag backward (1 - t) (by linarith) (by linarith)

private theorem arc_point (hr : 4 ≤ r) {u v : Vertex r} (edge : (graph r).Adj u v)
    (onArc : p ∈ Set.range (arc u v)) :
    (∃ w ∈ ({u, v} : Set (Vertex r)), position w = p) ∨ Inside p s(u, v) := by
  obtain ⟨t, rfl⟩ := onArc
  by_cases start : t = 0
  · exact Or.inl ⟨u, by simp, by simp [start]⟩
  by_cases finish : t = 1
  · exact Or.inl ⟨v, by simp, by simp [finish]⟩
  exact Or.inr (interior_point hr edge t (unitInterval.pos_iff_ne_zero.mpr start)
    (unitInterval.lt_one_iff_ne_one.mpr finish))

/-- An arc contains exactly its two assigned vertices and no other vertex. -/
theorem arc_vertices (hr : 4 ≤ r) {u v : Vertex r} (edge : (graph r).Adj u v) (w : Vertex r) :
    position w ∈ Set.range (arc u v) ↔ w ∈ ({u, v} : Set (Vertex r)) := by
  constructor
  · intro member
    rcases arc_point hr edge member with ⟨z, endpoint, same⟩ | interior
    · exact position_injective r same ▸ endpoint
    · exact False.elim interior.no_vertex
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact (arc _ _).source_mem_range
    · exact (arc _ _).target_mem_range

/-- Even when two distinct edges are incident, their paths intersect
only at the common endpoint. For disjoint edges the intersection is empty. -/
theorem arc_intersection (hr : 4 ≤ r) {u v a b : Vertex r}
    (edge : (graph r).Adj u v) (other : (graph r).Adj a b) (different : s(u, v) ≠ s(a, b)) :
    Set.range (arc u v) ∩ Set.range (arc a b) =
      position '' (({u, v} : Set (Vertex r)) ∩ {a, b}) := by
  apply Set.ext
  intro point
  constructor
  · rintro ⟨onLeft, onRight⟩
    rcases arc_point hr edge onLeft with ⟨w, left, rfl⟩ | first
    · exact ⟨w, ⟨left, (arc_vertices hr other w).mp onRight⟩, rfl⟩
    rcases arc_point hr other onRight with ⟨w, _, rfl⟩ | second
    · exact False.elim first.no_vertex
    · exact False.elim (different (first.unique second))
  · rintro ⟨w, ⟨left, right⟩, rfl⟩
    exact ⟨(arc_vertices hr edge w).mpr left, (arc_vertices hr other w).mpr right⟩

/-- Explicit planar embedding of the same simple graph used for the quota gap. -/
def drawing (hr : 4 ≤ r) : PlaneDrawing (graph r) where
  position := Prism.position
  distinct := position_injective r
  path {u v} _ := arc u v
  simple edge := arc_embedding edge
  reverse {u v} _ := arc_reverse u v
  incidence edge := arc_vertices hr edge
  intersection edge other := arc_intersection hr edge other

theorem planar (hr : 4 ≤ r) : Planar (graph r) := ⟨drawing hr⟩

#print axioms position_injective
#print axioms arc_embedding
#print axioms arc_reverse
#print axioms arc_vertices
#print axioms arc_intersection
#print axioms drawing
#print axioms planar

end Prism
end Sidep.Quota
