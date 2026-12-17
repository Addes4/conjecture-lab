module

public import Bonsai.Factor
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-! Segments and the weighted polynomial of Section 4.

Children are indexed by a finite type so that equal siblings still have distinct
occurrences. The order of these indices is immaterial after expansion modulo
`ForestIso`. Lengths in a skeleton are positive, but a second assignment used
to evaluate or expand it can be zero at any subset of the occurrences.
-/

@[expose] public section
noncomputable section
namespace Sidep.Bonsai
open Forest Finset Polynomial

/-- A segment ends in a leaf or a branching vertex. The length includes
the endpoint and all unary vertices above it in this segment. -/
inductive Skeleton where
  | node (length : ℕ) (positive : 0 < length) (arity : ℕ) (nonUnary : arity ≠ 1)
      (children : Fin arity → Skeleton)

namespace Skeleton

variable {a c : ℕ} {ha : 0 < a} {hc : c ≠ 1} {kids : Fin c → Skeleton}

/-- An occurrence is either this segment or an occurrence in a particular child. -/
abbrev Segment : Skeleton → Type
  | node _ _ _ _ children => Option (Σ i, (children i).Segment)

instance segmentFintype : (tree : Skeleton) → Fintype tree.Segment
  | node _ _ _ _ children =>
    letI := fun i => segmentFintype (children i)
    inferInstanceAs (Fintype (Option (Σ i, (children i).Segment)))

instance segmentDecidableEq : (tree : Skeleton) → DecidableEq tree.Segment
  | node _ _ _ _ children =>
    letI := fun i => segmentDecidableEq (children i)
    inferInstanceAs (DecidableEq (Option (Σ i, (children i).Segment)))

def top : (tree : Skeleton) → tree.Segment
  | node .. => none

def length : (tree : Skeleton) → tree.Segment → ℕ
  | node a _ _ _ _, none => a
  | node _ _ _ _ children, some ⟨i, v⟩ => (children i).length v

def arity : (tree : Skeleton) → tree.Segment → ℕ
  | node _ _ c _ _, none => c
  | node _ _ _ _ children, some ⟨i, v⟩ => (children i).arity v

theorem length_pos (tree : Skeleton) (v : tree.Segment) : 0 < tree.length v := by
  induction tree with
  | node a positive c nonUnary children ih =>
    rcases v with _ | ⟨i, v⟩
    · exact positive
    · exact ih i v

theorem arity_ne_one (tree : Skeleton) (v : tree.Segment) : tree.arity v ≠ 1 := by
  induction tree with
  | node a positive c nonUnary children ih =>
    rcases v with _ | ⟨i, v⟩
    · exact nonUnary
    · exact ih i v

/-- Restrict a length, variable or weight assignment to one child. -/
def restrictTo {α : Type*} (children : Fin c → Skeleton)
    (weights : Option (Σ i, (children i).Segment) → α) (i : Fin c) :
    (children i).Segment → α := fun v => weights (some ⟨i, v⟩)

theorem restrictTo_length_pow {R : Type*} [Monoid R] (s : R) (i : Fin c) :
    restrictTo kids (fun v => s ^ (node a ha c hc kids).length v) i =
      fun v => s ^ (kids i).length v := rfl

theorem sum_segments {R : Type*} [AddCommMonoid R]
    (f : (node a ha c hc kids).Segment → R) :
    ∑ v, f v = f none + ∑ i, ∑ v : (kids i).Segment, f (some ⟨i, v⟩) := by
  rw [Fintype.sum_option, Fintype.sum_sigma]

/-- The inclusion remembers the child index even when two children coincide. -/
def inChild (children : Fin c → Skeleton) (i : Fin c) :
    (children i).Segment ↪ Option (Σ j, (children j).Segment) where
  toFun v := some ⟨i, v⟩
  inj' := by
    intro u v equal
    simpa using equal

/-- The inclusive path from the root segment to an endpoint. -/
def path : (tree : Skeleton) → tree.Segment → Finset tree.Segment
  | node .., none => {none}
  | node _ _ _ _ children, some ⟨i, v⟩ =>
    insert none (((children i).path v).map (inChild children i))

theorem mem_path (tree : Skeleton) (v : tree.Segment) : v ∈ tree.path v := by
  induction tree with
  | node a positive c nonUnary children ih =>
    rcases v with _ | ⟨i, v⟩
    · exact mem_singleton_self _
    · exact mem_insert_of_mem (mem_map.mpr ⟨v, ih i v, rfl⟩)

def pathSum (tree : Skeleton) (lengths : tree.Segment → ℕ) (v : tree.Segment) : ℕ :=
  ∑ u ∈ tree.path v, lengths u

def level (tree : Skeleton) : tree.Segment → ℕ := tree.pathSum tree.length

def pathWeight {R : Type*} [CommMonoid R] (tree : Skeleton)
    (weights : tree.Segment → R) (v : tree.Segment) : R :=
  ∏ u ∈ tree.path v, weights u

theorem pathWeight_pow {R : Type*} [CommMonoid R] (tree : Skeleton) (s : R)
    (lengths : tree.Segment → ℕ) (v : tree.Segment) :
    tree.pathWeight (fun u => s ^ lengths u) v = s ^ tree.pathSum lengths v := by
  rw [pathWeight, pathSum, prod_pow_eq_pow_sum]

theorem pathWeight_pair {R : Type*} [CommMonoid R] (tree : Skeleton) (s x : R)
    (rounded : tree.Segment → ℕ) (v : tree.Segment) :
    tree.pathWeight (fun u => s ^ tree.length u * x ^ rounded u) v =
      s ^ tree.level v * x ^ tree.pathSum rounded v := by
  rw [pathWeight, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
  rfl

theorem pathWeight_top {R : Type*} [CommMonoid R]
    (weights : (node a ha c hc kids).Segment → R) :
    (node a ha c hc kids).pathWeight weights none = weights none := prod_singleton _ _

theorem pathWeight_child {R : Type*} [CommMonoid R]
    (weights : (node a ha c hc kids).Segment → R) (i : Fin c) (v : (kids i).Segment) :
    (node a ha c hc kids).pathWeight weights (some ⟨i, v⟩) =
      weights none * (kids i).pathWeight (restrictTo kids weights i) v := by
  rw [pathWeight, path, prod_insert, prod_map]
  · rfl
  · simp [inChild]

theorem pathSum_top (lengths : (node a ha c hc kids).Segment → ℕ) :
    (node a ha c hc kids).pathSum lengths none = lengths none := sum_singleton _ _

theorem pathSum_child (lengths : (node a ha c hc kids).Segment → ℕ)
    (i : Fin c) (v : (kids i).Segment) :
    (node a ha c hc kids).pathSum lengths (some ⟨i, v⟩) =
      lengths none + (kids i).pathSum (restrictTo kids lengths i) v := by
  rw [pathSum, path, sum_insert, sum_map]
  · rfl
  · simp [inChild]

theorem level_top : (node a ha c hc kids).level none = a :=
  pathSum_top (node a ha c hc kids).length

theorem level_child (i : Fin c) (v : (kids i).Segment) :
    (node a ha c hc kids).level (some ⟨i, v⟩) = a + (kids i).level v :=
  pathSum_child (node a ha c hc kids).length i v

theorem level_pos (tree : Skeleton) (v : tree.Segment) : 0 < tree.level v :=
  lt_of_lt_of_le (tree.length_pos v)
    (single_le_sum (f := tree.length) (fun _ _ => Nat.zero_le _) (tree.mem_path v))

/-! ### Expansion and compression -/

def stem : ℕ → Forest → Forest
  | 0, forest => forest
  | n + 1, forest => root (stem n forest)

def assemble : List Forest → Forest
  | [] => empty
  | first :: rest => join first (assemble rest)

/-- An arbitrary assignment of lengths can suppress a segment completely.
At a zero-length leaf the empty product is the empty forest. -/
def expandWith : (tree : Skeleton) → (tree.Segment → ℕ) → Forest
  | node _ _ _ _ children, lengths =>
    stem (lengths none) (assemble (List.ofFn fun i =>
      (children i).expandWith (restrictTo children lengths i)))

def expand (tree : Skeleton) : Forest := tree.expandWith tree.length

theorem expand_node :
    (node a ha c hc kids).expand = stem a (assemble (List.ofFn fun i => (kids i).expand)) := rfl

theorem expand_is_tree (tree : Skeleton) : ∃ children, tree.expand = root children := by
  cases tree with
  | node a positive c nonUnary children =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    rw [expand_node, stem]
    exact ⟨_, rfl⟩

def expandList (trees : List Skeleton) : Forest := assemble (trees.map expand)

private theorem assemble_append (first second : List Forest) :
    ForestIso (assemble (first ++ second)) (join (assemble first) (assemble second)) := by
  induction first with
  | nil => exact (ForestIso.empty_join _).symm
  | cons tree rest ih =>
    exact (ForestIso.join (.refl tree) ih).trans (ForestIso.join_assoc _ _ _).symm

/-- Grafting over a singleton extends the initial segment. All other
arities create a new segment of length one. -/
def graft (trees : List Skeleton) : Skeleton :=
  if singleton : trees.length = 1 then
    match trees.get ⟨0, by rw [singleton]; exact Nat.one_pos⟩ with
    | node a positive c nonUnary children =>
      node (a + 1) (Nat.succ_pos _) c nonUnary children
  else
    node 1 Nat.one_pos trees.length singleton trees.get

theorem expand_graft (trees : List Skeleton) :
    ForestIso (graft trees).expand (root (expandList trees)) := by
  by_cases singleton : trees.length = 1
  · rw [graft, dite_eq_left singleton]
    rcases trees with _ | ⟨first, rest⟩
    · simp at singleton
    have emptyRest : rest = [] := by simpa using singleton
    subst rest
    cases first with
    | node a positive c nonUnary children =>
      exact ForestIso.root (ForestIso.join_empty _).symm
  · have listed := List.map_ofFn (f := trees.get) (g := expand)
    rw [List.ofFn_get] at listed
    rw [graft, dite_eq_right singleton, expand_node, stem, stem, expandList, listed]
    exact .refl _

def compress : Forest → List Skeleton
  | empty => []
  | root children => [graft (compress children)]
  | join first second => compress first ++ compress second

theorem expand_compress (forest : Forest) : ForestIso (expandList (compress forest)) forest := by
  induction forest with
  | empty => exact .refl _
  | root children ih =>
    exact (ForestIso.join_empty _).trans ((expand_graft _).trans (.root ih))
  | join first second left right =>
    rw [compress, expandList, List.map_append]
    exact (assemble_append _ _).trans (.join left right)

/-- Every rooted tree expression has a positive, non-unary skeleton. -/
theorem expand_surjective (children : Forest) :
    ∃ tree : Skeleton, ForestIso tree.expand (root children) :=
  ⟨graft (compress children), (expand_graft _).trans (.root (expand_compress children))⟩

private theorem graft_list (trees : List Skeleton) (nonUnary : c ≠ 1)
    (children : Fin c → Skeleton) (listed : List.ofFn children = trees) :
    graft trees = node 1 Nat.one_pos c nonUnary children := by
  have count : c = trees.length := by rw [← listed, List.length_ofFn]
  subst c
  have same : children = trees.get :=
    List.ofFn_injective (by rw [listed, List.ofFn_get])
  rw [graft, dite_eq_right nonUnary, same]

private theorem compress_stem (forest : Forest) (nonUnary : c ≠ 1)
    (children : Fin c → Skeleton) (compressed : compress forest = List.ofFn children) (n : ℕ) :
    compress (stem (n + 1) forest) = [node (n + 1) (Nat.succ_pos n) c nonUnary children] := by
  induction n with
  | zero =>
    rw [stem, stem, compress, graft_list _ nonUnary children compressed.symm]
  | succ n ih =>
    rw [stem, compress, ih]
    rfl

private theorem compress_assemble (forests : List Forest) (trees : List Skeleton)
    (paired : forests.map compress = trees.map fun tree => [tree]) :
    compress (assemble forests) = trees := by
  have flat : compress (assemble forests) = (forests.map compress).flatten := by
    clear paired
    induction forests with
    | nil => rfl
    | cons first rest ih => rw [assemble, compress, ih, List.map_cons, List.flatten_cons]
  rw [flat, paired, ← List.flatMap_def, List.flatMap_singleton']

/-- Compression of a positive skeleton's own expansion recovers every
length and the chosen indexing of every child exactly. -/
theorem compress_expand (tree : Skeleton) : compress tree.expand = [tree] := by
  induction tree with
  | node a positive c nonUnary children ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    rw [expand_node]
    apply compress_stem
    apply compress_assemble
    rw [List.map_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext ih)

theorem compress_expandList (trees : List Skeleton) : compress (expandList trees) = trees := by
  unfold expandList
  apply compress_assemble
  simp only [List.map_map, Function.comp_def, compress_expand]

/-! ### Sizes and multiplicities -/

def totalLength (tree : Skeleton) : ℕ := ∑ v, tree.length v

def segmentCount (tree : Skeleton) : ℕ := Fintype.card tree.Segment

def leaves (tree : Skeleton) : ℕ := ∑ v, if tree.arity v = 0 then 1 else 0

theorem totalLength_node :
    (node a ha c hc kids).totalLength = a + ∑ i, (kids i).totalLength := by
  rw [totalLength, sum_segments]
  rfl

theorem segmentCount_node :
    (node a ha c hc kids).segmentCount = 1 + ∑ i, (kids i).segmentCount := by
  rw [segmentCount, Fintype.card_option, Fintype.card_sigma, Nat.add_comm]
  rfl

theorem leaves_node :
    (node a ha c hc kids).leaves = (if c = 0 then 1 else 0) + ∑ i, (kids i).leaves := by
  rw [leaves, sum_segments]
  rfl

theorem arity_sum (tree : Skeleton) : (∑ v, tree.arity v) + 1 = tree.segmentCount := by
  induction tree with
  | node a positive c nonUnary children ih =>
    rw [sum_segments, segmentCount_node]
    simp only [arity, ← ih, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    omega

/-- Natural subtraction makes leaves contribute zero to the branch surplus. -/
theorem surplus_leaves (tree : Skeleton) :
    (∑ v, (tree.arity v - 1)) + 1 = tree.leaves := by
  have count : ∑ v, (tree.arity v - 1 + 1) =
      ∑ v, (tree.arity v + if tree.arity v = 0 then 1 else 0) := by
    apply sum_congr rfl
    intro v _
    split <;> omega
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at count
  have edges := tree.arity_sum
  unfold segmentCount at edges
  unfold leaves
  omega

theorem leaves_pos (tree : Skeleton) : 0 < tree.leaves := by
  rw [← tree.surplus_leaves]
  exact Nat.succ_pos _

theorem segmentCount_le (tree : Skeleton) : tree.segmentCount ≤ 2 * tree.leaves - 1 := by
  have count : ∑ _ : tree.Segment, (1 : ℕ) ≤
      ∑ v, (tree.arity v - 1 + if tree.arity v = 0 then 1 else 0) := by
    apply sum_le_sum
    intro v _
    have := tree.arity_ne_one v
    split <;> omega
  rw [sum_const, card_univ, smul_eq_mul, mul_one, sum_add_distrib] at count
  change tree.segmentCount ≤ (∑ v, (tree.arity v - 1)) + tree.leaves at count
  have := tree.surplus_leaves
  omega

theorem level_le_totalLength (tree : Skeleton) (v : tree.Segment) :
    tree.level v ≤ tree.totalLength :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem order_stem (n : ℕ) (forest : Forest) : order (stem n forest) = n + order forest := by
  induction n with
  | zero => rw [stem, zero_add]
  | succ n ih =>
    rw [stem, order, ih]
    omega

private theorem order_assemble (forests : List Forest) :
    order (assemble forests) = (forests.map order).sum := by
  induction forests with
  | nil => rfl
  | cons first rest ih => rw [assemble, order, ih, List.map_cons, List.sum_cons]

theorem order_expandWith (tree : Skeleton) (lengths : tree.Segment → ℕ) :
    order (tree.expandWith lengths) = ∑ v, lengths v := by
  induction tree with
  | node a positive c nonUnary children ih =>
    rw [expandWith, order_stem, order_assemble, List.map_ofFn, List.sum_ofFn, sum_segments]
    simp only [Function.comp_apply, ih, restrictTo]

theorem order_expand (tree : Skeleton) : order tree.expand = tree.totalLength :=
  tree.order_expandWith tree.length

theorem order_expand_pos (tree : Skeleton) : 0 < order tree.expand := by
  rw [order_expand]
  exact lt_of_lt_of_le (tree.level_pos tree.top) (tree.level_le_totalLength tree.top)

/-- Leaves counted directly on the expanded syntax. A child forest of
order zero may contain arbitrarily many joins of empty expressions. -/
def forestLeaves : Forest → ℕ
  | empty => 0
  | root children => if order children = 0 then 1 else forestLeaves children
  | join first second => forestLeaves first + forestLeaves second

theorem forestLeaves_iso {first second : Forest} (iso : ForestIso first second) :
    forestLeaves first = forestLeaves second := by
  induction iso with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | root children ih => rw [forestLeaves, forestLeaves, children.order_eq, ih]
  | join _ _ left right => rw [forestLeaves, forestLeaves, left, right]
  | join_empty => exact add_zero _
  | join_comm => exact add_comm _ _
  | join_assoc => exact add_assoc _ _ _

private theorem forestLeaves_assemble (forests : List Forest) :
    forestLeaves (assemble forests) = (forests.map forestLeaves).sum := by
  induction forests with
  | nil => rfl
  | cons first rest ih => rw [assemble, forestLeaves, ih, List.map_cons, List.sum_cons]

private theorem forestLeaves_stem (n : ℕ) (forest : Forest) :
    forestLeaves (stem (n + 1) forest) =
      if order forest = 0 then 1 else forestLeaves forest := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stem, forestLeaves, ite_eq_right, ih]
    rw [order_stem]
    omega

theorem forestLeaves_expand (tree : Skeleton) : forestLeaves tree.expand = tree.leaves := by
  induction tree with
  | node a positive c nonUnary children ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    rw [expand_node, forestLeaves_stem, order_assemble, forestLeaves_assemble,
      List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn, leaves_node]
    simp only [Function.comp_apply, ih]
    by_cases zero : c = 0
    · subst c
      simp
    · have child : Fin c := ⟨0, Nat.pos_of_ne_zero zero⟩
      have positiveOrder : 0 < ∑ i, order (children i).expand :=
        sum_pos (fun i _ => (children i).order_expand_pos) ⟨child, mem_univ _⟩
      rw [ite_eq_right positiveOrder.ne', ite_eq_right zero, zero_add]

/-! ### Signed levels and the original depth profile, equation (6) -/

def signAt (tree : Skeleton) (v : tree.Segment) : ℤ := 1 - (tree.arity v : ℤ)

def sigma (tree : Skeleton) (j : ℕ) : ℤ :=
  ∑ v with tree.level v = j, tree.signAt v

theorem sigma_zero (tree : Skeleton) : tree.sigma 0 = 0 := by
  apply sum_eq_zero
  intro v hv
  exact ((tree.level_pos v).ne' (mem_filter.mp hv).2).elim

theorem sign_sum (tree : Skeleton) : ∑ v, tree.signAt v = 1 := by
  have edges := congrArg (fun n : ℕ => (n : ℤ)) tree.arity_sum
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_one, segmentCount] at edges
  simp only [signAt, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  omega

theorem sign_abs_sum (tree : Skeleton) :
    ∑ v, (tree.signAt v).natAbs = 2 * tree.leaves - 1 := by
  have value (n : ℕ) : (1 - (n : ℤ)).natAbs = n - 1 + if n = 0 then 1 else 0 := by
    split <;> omega
  simp only [signAt, value, sum_add_distrib]
  change (∑ v, (tree.arity v - 1)) + tree.leaves = _
  have := tree.surplus_leaves
  omega

/-- The first moment counts each length once, even for a different,
possibly zero, assignment of lengths. -/
theorem sign_pathSum (tree : Skeleton) (lengths : tree.Segment → ℕ) :
    ∑ v, tree.signAt v * (tree.pathSum lengths v : ℤ) = ↑(∑ v, lengths v) := by
  induction tree with
  | node a positive c nonUnary children ih =>
    have child (i : Fin c) :
        ∑ v, (children i).signAt v *
          (((lengths none : ℕ) : ℤ) + ((children i).pathSum
            (restrictTo children lengths i) v : ℤ)) =
          (lengths none : ℤ) + ↑(∑ v, lengths (some ⟨i, v⟩)) := by
      rw [show (∑ v, lengths (some ⟨i, v⟩)) = ∑ v, restrictTo children lengths i v from rfl]
      simp only [mul_add, sum_add_distrib, ← sum_mul, sign_sum, one_mul, ih]
    have signChild (i : Fin c) (v : (children i).Segment) :
        (node a positive c nonUnary children).signAt (some ⟨i, v⟩) =
          (children i).signAt v := rfl
    rw [sum_segments, sum_segments (f := lengths), pathSum_top]
    simp only [pathSum_child, signChild, Nat.cast_add, child, sum_add_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]
    change (1 - (c : ℤ)) * (lengths none : ℤ) + _ = _
    ring

variable {R : Type*} [CommRing R]

/-- Grouping by level permits many branches and leaves to share one level. -/
theorem sigma_sum_mul (tree : Skeleton) (f : ℕ → R) :
    ∑ j ∈ range (tree.totalLength + 1), (tree.sigma j : R) * f j =
      ∑ v, (1 - (tree.arity v : R)) * f (tree.level v) := by
  have bound (v : tree.Segment) (_ : v ∈ univ) :
      tree.level v ∈ range (tree.totalLength + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (tree.level_le_totalLength v))
  rw [← sum_fiberwise_of_maps_to bound (fun v => (1 - (tree.arity v : R)) * f (tree.level v))]
  apply sum_congr rfl
  intro j _
  rw [sigma, Int.cast_sum, sum_mul]
  apply sum_congr rfl
  intro v hv
  simp [signAt, (mem_filter.mp hv).2]

theorem sigma_sum (tree : Skeleton) :
    ∑ j ∈ range (tree.totalLength + 1), tree.sigma j = 1 := by
  simpa [signAt] using (tree.sigma_sum_mul (fun _ => (1 : ℤ))).trans
    (by simpa only [mul_one, signAt] using tree.sign_sum)

theorem sigma_moment (tree : Skeleton) :
    ∑ j ∈ range (tree.totalLength + 1), (j : ℤ) * tree.sigma j = (order tree.expand : ℤ) := by
  rw [order_expand]
  have grouped := tree.sigma_sum_mul (fun j => (j : ℤ))
  simp only [Int.cast_id] at grouped
  simp_rw [mul_comm (_ : ℤ) (tree.sigma _)]
  exact grouped.trans (tree.sign_pathSum tree.length)

/-- This counts vertices of the expanded syntax at depth `j`, with the
root at depth zero. No endpoint statistics enter the definition. -/
def depthCount : Forest → ℕ → ℕ
  | empty, _ => 0
  | root _, 0 => 1
  | root children, j + 1 => depthCount children j
  | join first second, j => depthCount first j + depthCount second j

theorem depthCount_iso {first second : Forest} (iso : ForestIso first second) (j : ℕ) :
    depthCount first j = depthCount second j := by
  induction iso generalizing j with
  | refl => rfl
  | symm _ ih => exact (ih j).symm
  | trans _ _ left right => exact (left j).trans (right j)
  | root _ ih => cases j with
    | zero => rfl
    | succ j => exact ih j
  | join _ _ left right => rw [depthCount, depthCount, left, right]
  | join_empty => exact add_zero _
  | join_comm => exact add_comm _ _
  | join_assoc => exact add_assoc _ _ _

def depthSum (s : R) : Forest → R
  | empty => 0
  | root children => 1 + s * depthSum s children
  | join first second => depthSum s first + depthSum s second

theorem depthSum_eq (s : R) (forest : Forest) (n : ℕ) (bound : order forest ≤ n) :
    depthSum s forest = ∑ j ∈ range n, (depthCount forest j : R) * s ^ j := by
  induction forest generalizing n with
  | empty => simp [depthSum, depthCount]
  | root children ih =>
    rw [order] at bound
    cases n with
    | zero => omega
    | succ n =>
      rw [depthSum, ih n (by omega), sum_range_succ', mul_sum]
      simp only [depthCount, Nat.cast_one, pow_zero, pow_succ', one_mul]
      rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [mul_left_comm]
  | join first second left right =>
    rw [order] at bound
    simp only [depthSum, depthCount, Nat.cast_add, add_mul, sum_add_distrib]
    rw [left n (by omega), right n (by omega)]

private theorem depthSum_stem (s : R) (n : ℕ) (forest : Forest) :
    (1 - s) * depthSum s (stem n forest) =
      1 - s ^ n + s ^ n * ((1 - s) * depthSum s forest) := by
  induction n with
  | zero => simp [stem]
  | succ n ih =>
    rw [stem, depthSum, pow_succ']
    calc
      _ = 1 - s + s * ((1 - s) * depthSum s (stem n forest)) := by ring
      _ = _ := by rw [ih]; ring

private theorem depthSum_assemble (s : R) (forests : List Forest) :
    depthSum s (assemble forests) = (forests.map (depthSum s)).sum := by
  induction forests with
  | nil => rfl
  | cons first rest ih => rw [assemble, depthSum, ih, List.map_cons, List.sum_cons]

/-- The signed endpoint sum with the product of the weights on each path. -/
def boundary (tree : Skeleton) (weights : tree.Segment → R) : R :=
  ∑ v, (1 - (tree.arity v : R)) * tree.pathWeight weights v

theorem boundary_node (weights : (node a ha c hc kids).Segment → R) :
    (node a ha c hc kids).boundary weights =
      (1 - (c : R)) * weights none +
        weights none * ∑ i, (kids i).boundary (restrictTo kids weights i) := by
  rw [boundary, sum_segments, pathWeight_top]
  simp only [pathWeight_child, arity, boundary, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro v _
  rw [mul_left_comm]

theorem boundary_pow (tree : Skeleton) (s : R) :
    tree.boundary (fun v => s ^ tree.length v) =
      ∑ j ∈ range (tree.totalLength + 1), (tree.sigma j : R) * s ^ j := by
  rw [boundary, tree.sigma_sum_mul (fun j => s ^ j)]
  simp only [pathWeight_pow, level]

private theorem boundary_depthSum (tree : Skeleton) (s : R) :
    1 - tree.boundary (fun v => s ^ tree.length v) = (1 - s) * depthSum s tree.expand := by
  induction tree with
  | node a positive c nonUnary children ih =>
    have child :
        (1 - s) * (∑ i, depthSum s (children i).expand) =
        (c : R) - ∑ i, (children i).boundary (fun v => s ^ (children i).length v) := by
      rw [mul_sum]
      simp only [← ih, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [boundary_node, expand_node, depthSum_stem, depthSum_assemble,
      List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply, restrictTo_length_pow, length, child]
    ring

theorem level_identity (tree : Skeleton) (s : R) :
    1 - ∑ j ∈ range (tree.totalLength + 1), (tree.sigma j : R) * s ^ j =
      (1 - s) * ∑ j ∈ range tree.totalLength, (depthCount tree.expand j : R) * s ^ j := by
  rw [← boundary_pow, boundary_depthSum, depthSum_eq s tree.expand _ tree.order_expand.le]

/-! ### Arbitrary segment factors and the graft recursion, equation (7) -/

/-- Evaluate `G` with any separate weight at each occurrence. For the
original polynomial take `weights v = s ^ tree.length v`. -/
def weighted : (tree : Skeleton) → R → (tree.Segment → R) → R
  | node _ _ _ _ children, ξ, weights =>
    ξ * (1 - weights none) + weights none *
      ∏ i, (children i).weighted ξ (restrictTo children weights i)

variable {S : Type*} [CommRing S]

theorem map_weighted (tree : Skeleton) (f : R →+* S) (ξ : R) (weights : tree.Segment → R) :
    f (tree.weighted ξ weights) = tree.weighted (f ξ) (fun v => f (weights v)) := by
  induction tree with
  | node a positive c nonUnary children ih =>
    rw [weighted, weighted, map_add, map_mul, map_sub, map_one, map_mul, map_prod]
    congr 2
    exact prod_congr rfl fun i _ => ih i (restrictTo children weights i)

theorem weighted_one (tree : Skeleton) (weights : tree.Segment → R) :
    tree.weighted 1 weights = 1 := by
  induction tree with
  | node a positive c nonUnary children ih =>
    rw [weighted]
    simp [ih]

private theorem subtreePoly_assemble (forests : List Forest) :
    subtreePoly (assemble forests) = (forests.map subtreePoly).prod := by
  induction forests with
  | nil => rfl
  | cons first rest ih => rw [assemble, subtreePoly, ih, List.map_cons, List.prod_cons]

theorem expandList_perm {first second : List Skeleton} (permutation : first.Perm second) :
    ForestIso (expandList first) (expandList second) := by
  rw [← subtreePoly_eq_iff, expandList, expandList, subtreePoly_assemble, subtreePoly_assemble]
  exact ((permutation.map expand).map subtreePoly).prod_eq

theorem scaled_stem (n : ℕ) (forest : Forest) :
    scaleBoundary (subtreePoly (stem n forest)) =
      C X * (1 - X ^ n) + X ^ n * scaleBoundary (subtreePoly forest) := by
  induction n with
  | zero => simp [stem]
  | succ n ih =>
    rw [stem, subtreePoly, map_add, map_mul, scaleBoundary_C_X, scaleBoundary_X, ih, pow_succ']
    ring

/-- Even a zero rounded length gives exactly the scaled Burghart polynomial
of the corresponding forest, with the vanished segment omitted. -/
theorem scaled_expandWith (tree : Skeleton) (lengths : tree.Segment → ℕ) :
    scaleBoundary (subtreePoly (tree.expandWith lengths)) =
      tree.weighted (C X : ℚ[X][X]) (fun v => X ^ lengths v) := by
  induction tree with
  | node a positive c nonUnary children ih =>
    rw [expandWith, scaled_stem, subtreePoly_assemble, List.map_ofFn, List.prod_ofFn,
      map_prod, weighted]
    congr 2
    exact prod_congr rfl fun i _ => ih i (restrictTo children lengths i)

theorem scaled_expand (tree : Skeleton) :
    scaleBoundary (subtreePoly tree.expand) =
      tree.weighted (C X : ℚ[X][X]) (fun v => X ^ tree.length v) :=
  tree.scaled_expandWith tree.length

theorem weighted_pow_eq_iff {first second : Skeleton}
    (left : first.Segment → ℕ) (right : second.Segment → ℕ) :
    first.weighted (C X : ℚ[X][X]) (fun v => X ^ left v) =
      second.weighted (C X : ℚ[X][X]) (fun v => X ^ right v) ↔
    ForestIso (first.expandWith left) (second.expandWith right) := by
  rw [← scaled_expandWith, ← scaled_expandWith, scaledSubtreePoly_eq_iff]

/-- For differentiation in `ξ` use it as the outer indeterminate, with
all segment weights in the coefficient ring. -/
def weightedPoly (tree : Skeleton) (weights : tree.Segment → R) : R[X] :=
  tree.weighted X (fun v => C (weights v))

theorem weightedPoly_node (weights : (node a ha c hc kids).Segment → R) :
    (node a ha c hc kids).weightedPoly weights =
      X * C (1 - weights none) + C (weights none) *
        ∏ i, (kids i).weightedPoly (restrictTo kids weights i) := by
  rw [map_sub, map_one]
  rfl

theorem eval_weightedPoly (tree : Skeleton) (weights : tree.Segment → R) (ξ : R) :
    (tree.weightedPoly weights).eval ξ = tree.weighted ξ weights := by
  change evalRingHom ξ (tree.weightedPoly weights) = _
  rw [weightedPoly, map_weighted]
  simp

theorem map_weightedPoly (tree : Skeleton) (f : R →+* S) (weights : tree.Segment → R) :
    (tree.weightedPoly weights).map f = tree.weightedPoly (fun v => f (weights v)) := by
  change mapRingHom f (tree.weightedPoly weights) = _
  rw [weightedPoly, map_weighted]
  simp [weightedPoly]

/-- One independent variable for every segment, including identical siblings. -/
def independent (tree : Skeleton) : Polynomial (MvPolynomial tree.Segment ℤ) :=
  tree.weightedPoly MvPolynomial.X

theorem specialize_independent (tree : Skeleton) (weights : tree.Segment → R) :
    tree.independent.map (MvPolynomial.eval₂Hom (Int.castRingHom R) weights) =
      tree.weightedPoly weights := by
  rw [independent, map_weightedPoly]
  simp only [MvPolynomial.eval₂Hom_X']

theorem weightedPoly_ne_zero [Nontrivial R] (tree : Skeleton) (weights : tree.Segment → R) :
    tree.weightedPoly weights ≠ 0 := by
  intro zero
  have value := tree.eval_weightedPoly weights 1
  rw [zero, eval_zero, weighted_one] at value
  exact zero_ne_one value

/-- The degree in `ξ` counts leaves. At branches the product has degree
at least two; at a leaf only `1 - weights v` must not vanish. -/
theorem weightedPoly_natDegree [IsDomain R] (tree : Skeleton) (weights : tree.Segment → R)
    (nonzero : ∀ v, weights v ≠ 0)
    (leaf : ∀ v, tree.arity v = 0 → weights v ≠ 1) :
    (tree.weightedPoly weights).natDegree = tree.leaves := by
  induction tree with
  | node a positive c nonUnary children ih =>
    rw [weightedPoly_node, leaves_node]
    by_cases zero : c = 0
    · subst c
      have linear : (C (1 - weights none) : R[X]) ≠ 0 :=
        C_ne_zero.mpr (sub_ne_zero.mpr (leaf none rfl).symm)
      rw [Fintype.prod_empty, Fintype.sum_empty, mul_one, natDegree_add_C,
        natDegree_X_mul linear, natDegree_C]
      simp
    · have degree (i : Fin c) :
          ((children i).weightedPoly (restrictTo children weights i)).natDegree =
            (children i).leaves :=
        ih i _ (fun v => nonzero (some ⟨i, v⟩)) (fun v => leaf (some ⟨i, v⟩))
      have product := natDegree_prod univ
        (fun i => (children i).weightedPoly (restrictTo children weights i))
        (fun i _ => (children i).weightedPoly_ne_zero _)
      simp only [degree] at product
      have many : 2 ≤ ∑ i, (children i).leaves := by
        calc
          2 ≤ c := by omega
          _ = ∑ _ : Fin c, (1 : ℕ) := by simp
          _ ≤ _ := sum_le_sum fun i _ => (children i).leaves_pos
      rw [ite_eq_right zero, zero_add, natDegree_add_eq_right_of_natDegree_lt,
        natDegree_C_mul (nonzero none), product]
      rw [natDegree_C_mul (nonzero none), product]
      apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_X, natDegree_C]
      omega

theorem degree_xi (tree : Skeleton) :
    (tree.weightedPoly (fun v => (X : ℚ[X]) ^ tree.length v)).natDegree = tree.leaves := by
  apply weightedPoly_natDegree
  · exact fun _ => pow_ne_zero _ X_ne_zero
  · intro v _ equal
    have degree := congrArg natDegree equal
    rw [natDegree_X_pow, natDegree_one] at degree
    exact (tree.length_pos v).ne' degree

/-! ### Interactions, equation (8) -/

def interaction (values : Fin c → R) : R :=
  (∏ i, values i) - (∑ i, values i) + (c : R) - 1

/-- Expanding the product, the empty subset contributes one and the
singletons give exactly the linear terms. -/
theorem interaction_expansion (values : Fin c → R) :
    interaction values =
      ∑ subset ∈ (univ : Finset (Fin c)).powerset with 2 ≤ subset.card,
        ∏ i ∈ subset, (values i - 1) := by
  have small : (univ : Finset (Fin c)).powerset.filter (fun subset => ¬ 2 ≤ subset.card) =
      powersetCard 0 univ ∪ powersetCard 1 univ := by
    ext subset
    simp only [mem_filter, mem_powerset, mem_union, mem_powersetCard, subset_univ,
      true_and]
    omega
  have product := prod_add_one (f := fun i => values i - 1) univ
  rw [← sum_filter_add_sum_filter_not _ (fun subset => 2 ≤ subset.card), small,
    sum_union (disjoint_powersetCard_of_ne zero_ne_one _ _), powersetCard_zero,
    powersetCard_one, sum_singleton, prod_empty, sum_map] at product
  simp only [sub_add_cancel, Function.Embedding.coeFn_mk, prod_singleton, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at product
  rw [interaction, product]
  ring

theorem interaction_eq_zero (values : Fin c → R) (few : c ≤ 1) : interaction values = 0 := by
  rw [interaction_expansion]
  apply sum_eq_zero
  intro subset member
  have large := (mem_filter.mp member).2
  have bound := card_le_univ subset
  rw [Fintype.card_fin] at bound
  omega

theorem square_dvd_interaction (values : Fin c → R) (factor : R)
    (vanish : ∀ i, factor ∣ values i - 1) : factor ^ 2 ∣ interaction values := by
  rw [interaction_expansion]
  apply dvd_sum
  intro subset member
  have product := prod_dvd_prod_of_dvd (s := subset) (fun _ => factor)
    (fun i => values i - 1) (fun i _ => vanish i)
  rw [prod_const] at product
  exact (pow_dvd_pow factor (mem_filter.mp member).2).trans product

/-- The interaction uses only the descendant segment weights, not the path
to the endpoint. The path factor enters separately in the telescope. -/
def interactionAt : (tree : Skeleton) → R → (tree.Segment → R) → tree.Segment → R
  | node _ _ _ _ children, ξ, weights, none =>
    interaction fun i => (children i).weighted ξ (restrictTo children weights i)
  | node _ _ _ _ children, ξ, weights, some ⟨i, v⟩ =>
    (children i).interactionAt ξ (restrictTo children weights i) v

theorem interactionAt_eq_zero (tree : Skeleton) (ξ : R) (weights : tree.Segment → R)
    (v : tree.Segment) (few : tree.arity v ≤ 1) : tree.interactionAt ξ weights v = 0 := by
  induction tree with
  | node a positive c nonUnary children ih =>
    rcases v with _ | ⟨i, v⟩
    · exact interaction_eq_zero _ few
    · exact ih i (restrictTo children weights i) v few

/-- Double vanishing holds in the polynomial ring, including when the
coefficients are polynomials in independent segment variables. -/
theorem interactionAt_double (tree : Skeleton) (weights : tree.Segment → R) (v : tree.Segment) :
    (X - 1) ^ 2 ∣ tree.interactionAt (X : R[X]) (fun u => C (weights u)) v := by
  induction tree with
  | node a positive c nonUnary children ih =>
    rcases v with _ | ⟨i, v⟩
    · apply square_dvd_interaction
        (fun i => (children i).weightedPoly (restrictTo children weights i))
      intro i
      rw [← C_1, dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_weightedPoly,
        weighted_one, eval_C, sub_self]
    · exact ih i (restrictTo children weights i) v

/-! ### Path-weighted telescope and its derivative, equation (9) -/

def interactions (tree : Skeleton) (ξ : R) (weights : tree.Segment → R) : R :=
  ∑ v, tree.pathWeight weights v * tree.interactionAt ξ weights v

theorem interactions_branches (tree : Skeleton) (ξ : R) (weights : tree.Segment → R) :
    tree.interactions ξ weights =
      ∑ v with 2 ≤ tree.arity v, tree.pathWeight weights v * tree.interactionAt ξ weights v := by
  unfold interactions
  symm
  apply sum_subset (filter_subset _ _)
  intro v hv outside
  have small : ¬ 2 ≤ tree.arity v := fun large => outside (mem_filter.mpr ⟨hv, large⟩)
  rw [tree.interactionAt_eq_zero _ _ _ (by omega), mul_zero]

private theorem interactions_node (ξ : R) (weights : (node a ha c hc kids).Segment → R) :
    (node a ha c hc kids).interactions ξ weights =
      weights none * interaction (fun i => (kids i).weighted ξ (restrictTo kids weights i)) +
      weights none * ∑ i, (kids i).interactions ξ (restrictTo kids weights i) := by
  rw [interactions, sum_segments, pathWeight_top]
  simp only [pathWeight_child, interactionAt, interactions, mul_sum, mul_assoc]

theorem telescope (tree : Skeleton) (ξ : R) (weights : tree.Segment → R) :
    tree.weighted ξ weights =
      1 + (ξ - 1) * (1 - tree.boundary weights) + tree.interactions ξ weights := by
  induction tree with
  | node a positive c nonUnary children ih =>
    have total :
        ∑ i, (children i).weighted ξ (restrictTo children weights i) =
        (c : R) + (ξ - 1) * ((c : R) -
          ∑ i, (children i).boundary (restrictTo children weights i)) +
          ∑ i, (children i).interactions ξ (restrictTo children weights i) := by
      simp only [ih, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [weighted, boundary_node, interactions_node, interaction, total]
    ring

theorem telescope_lengths (tree : Skeleton) (s ξ : R) :
    tree.weighted ξ (fun u => s ^ tree.length u) =
      1 + (ξ - 1) * (1 - ∑ j ∈ range (tree.totalLength + 1), (tree.sigma j : R) * s ^ j) +
      ∑ v with 2 ≤ tree.arity v,
        s ^ tree.level v * tree.interactionAt ξ (fun u => s ^ tree.length u) v := by
  rw [telescope, boundary_pow, interactions_branches]
  simp only [pathWeight_pow, level]

theorem map_boundary (tree : Skeleton) (f : R →+* S) (weights : tree.Segment → R) :
    f (tree.boundary weights) = tree.boundary (fun v => f (weights v)) := by
  simp only [boundary, pathWeight, map_sum, map_mul, map_sub, map_one, map_natCast, map_prod]

theorem weightedPoly_linear (tree : Skeleton) (weights : tree.Segment → R) :
    (X - 1) ^ 2 ∣ tree.weightedPoly weights - (1 + (X - 1) * C (1 - tree.boundary weights)) := by
  rw [weightedPoly, telescope, map_sub, map_one, map_boundary, add_sub_cancel_left]
  exact dvd_sum fun v _ => dvd_mul_of_dvd_right (tree.interactionAt_double weights v) _

theorem derivative_weightedPoly (tree : Skeleton) (weights : tree.Segment → R) :
    (derivative (tree.weightedPoly weights)).eval 1 = 1 - tree.boundary weights := by
  obtain ⟨rest, factorization⟩ := tree.weightedPoly_linear weights
  have differentiated := congrArg (fun p : R[X] => (derivative p).eval 1) factorization
  apply sub_eq_zero.mp
  simpa [pow_two, derivative_mul] using differentiated

/-- In particular, the first derivative in `ξ` at one recovers the signed
endpoint profile. Here `s` may itself be a polynomial indeterminate. -/
theorem endpoint_derivative (tree : Skeleton) (s : R) :
    (derivative (tree.weightedPoly (fun v => s ^ tree.length v))).eval 1 =
      1 - ∑ j ∈ range (tree.totalLength + 1), (tree.sigma j : R) * s ^ j := by
  rw [derivative_weightedPoly, boundary_pow]

/-! ### Subset-sum breakpoints and transport of coefficients under rounding -/

/-- The two kinds of polynomial that enter the first-difference formula:
`none` selects `G` (before its minus sign), `some v` selects `I_v`. -/
def piece (tree : Skeleton) (location : Option tree.Segment) (ξ : R)
    (weights : tree.Segment → R) : R :=
  match location with
  | none => tree.weighted ξ weights
  | some v => tree.interactionAt ξ weights v

theorem map_interactionAt (tree : Skeleton) (f : R →+* S) (ξ : R)
    (weights : tree.Segment → R) (v : tree.Segment) :
    f (tree.interactionAt ξ weights v) =
      tree.interactionAt (f ξ) (fun u => f (weights u)) v := by
  induction tree with
  | node a positive c nonUnary children ih =>
    rcases v with _ | ⟨i, v⟩
    · simp only [interactionAt, interaction, map_add, map_sub, map_prod, map_sum, map_weighted,
        map_natCast, map_one]
      rfl
    · exact ih i (restrictTo children weights i) v

theorem map_piece (tree : Skeleton) (location : Option tree.Segment) (f : R →+* S)
    (ξ : R) (weights : tree.Segment → R) :
    f (tree.piece location ξ weights) = tree.piece location (f ξ) (fun v => f (weights v)) := by
  cases location with
  | none => exact tree.map_weighted f ξ weights
  | some v => exact tree.map_interactionAt f ξ weights v

/-- Here the segment variables are outermost, so each monomial has a
coefficient in the ring containing `ξ`. -/
def piecePolynomial (tree : Skeleton) (location : Option tree.Segment) (ξ : R) :
    MvPolynomial tree.Segment R :=
  tree.piece location (MvPolynomial.C ξ) MvPolynomial.X

variable {ι : Type*}

private theorem weighted_degree_bound (tree : Skeleton) (variableIndex : ι) (ξ : R)
    (weights : tree.Segment → MvPolynomial ι R) :
    (tree.weighted (MvPolynomial.C ξ) weights).degreeOf variableIndex ≤
      ∑ v, (weights v).degreeOf variableIndex := by
  induction tree with
  | node a positive c nonUnary children ih =>
    rw [weighted, sum_segments]
    apply (MvPolynomial.degreeOf_add_le _ _ _).trans
    apply max_le
    · apply (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
      apply (MvPolynomial.degreeOf_sub_le _ _ _).trans
      rw [MvPolynomial.degreeOf_one, Nat.zero_max]
      exact Nat.le_add_right _ _
    · apply (MvPolynomial.degreeOf_mul_le _ _ _).trans
      apply Nat.add_le_add_left
      apply (MvPolynomial.degreeOf_prod_le _ _ _).trans
      exact sum_le_sum fun i _ => ih i (restrictTo children weights i)

private theorem interaction_degree_bound (variableIndex : ι)
    (values : Fin c → MvPolynomial ι R) :
    (interaction values).degreeOf variableIndex ≤ ∑ i, (values i).degreeOf variableIndex := by
  rw [interaction_expansion]
  apply (MvPolynomial.degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro subset _
  apply (MvPolynomial.degreeOf_prod_le _ _ _).trans
  apply le_trans _
    (sum_le_sum_of_subset_of_nonneg (subset_univ subset) (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro i _
  apply (MvPolynomial.degreeOf_sub_le _ _ _).trans
  rw [MvPolynomial.degreeOf_one, Nat.max_zero]

private theorem interactionAt_degree_bound (tree : Skeleton) (variableIndex : ι) (ξ : R)
    (weights : tree.Segment → MvPolynomial ι R) (v : tree.Segment) :
    (tree.interactionAt (MvPolynomial.C ξ) weights v).degreeOf variableIndex ≤
      ∑ u, (weights u).degreeOf variableIndex := by
  induction tree with
  | node a positive c nonUnary children ih =>
    rw [sum_segments]
    apply le_trans _ (Nat.le_add_left _ _)
    rcases v with _ | ⟨i, v⟩
    · rw [interactionAt]
      apply (interaction_degree_bound _ _).trans
      exact sum_le_sum fun i _ =>
        (children i).weighted_degree_bound variableIndex ξ (restrictTo children weights i)
    · apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
      exact ih i (restrictTo children weights i) v

/-- Every occurrence is used at most once in a monomial. This is a
degree bound on the actual polynomials, not a restriction on the weights. -/
theorem piece_multiaffine [Nontrivial R] (tree : Skeleton) (location : Option tree.Segment)
    (ξ : R) (v : tree.Segment) : (tree.piecePolynomial location ξ).degreeOf v ≤ 1 := by
  have once : (∑ u, (MvPolynomial.X u : MvPolynomial tree.Segment R).degreeOf v) = 1 := by
    simp [MvPolynomial.degreeOf_X]
  rw [← once]
  cases location with
  | none => exact tree.weighted_degree_bound v ξ MvPolynomial.X
  | some u => exact tree.interactionAt_degree_bound v ξ MvPolynomial.X u

theorem piece_expansion [Nontrivial R] (tree : Skeleton) (location : Option tree.Segment)
    (f : R →+* S) (ξ : R) (weights : tree.Segment → S) :
    tree.piece location (f ξ) weights =
      ∑ term ∈ (tree.piecePolynomial location ξ).support,
        f ((tree.piecePolynomial location ξ).coeff term) * ∏ v ∈ term.support, weights v := by
  have specialized : (tree.piecePolynomial location ξ).eval₂ f weights =
      tree.piece location (f ξ) weights := by
    change MvPolynomial.eval₂Hom f weights (tree.piecePolynomial location ξ) = _
    rw [piecePolynomial, map_piece]
    simp only [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
  rw [← specialized, MvPolynomial.eval₂_eq]
  apply sum_congr rfl
  intro term present
  congr 1
  apply prod_congr rfl
  intro v hv
  have degree := MvPolynomial.degreeOf_le_iff.mp (tree.piece_multiaffine location ξ v) term present
  have positive := Finsupp.mem_support_iff.mp hv
  rw [show term v = 1 by omega, pow_one]

/-- The outer `X` is `s`. Taking `weights v = x ^ rounded v` retains
both lengths in the same polynomial. -/
def liftedPiece (tree : Skeleton) (location : Option tree.Segment) (ξ : R)
    (weights : tree.Segment → R) : R[X] :=
  tree.piece location (C ξ) (fun v => X ^ tree.length v * C (weights v))

theorem liftedPiece_coeff [Nontrivial R] (tree : Skeleton) (location : Option tree.Segment)
    (ξ : R) (weights : tree.Segment → R) (n : ℕ) :
    (tree.liftedPiece location ξ weights).coeff n =
      ∑ term ∈ (tree.piecePolynomial location ξ).support
        with (∑ v ∈ term.support, tree.length v) = n,
        (tree.piecePolynomial location ξ).coeff term * ∏ v ∈ term.support, weights v := by
  rw [liftedPiece, piece_expansion, finsetSum_coeff, sum_filter]
  apply sum_congr rfl
  intro term _
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← map_prod, mul_comm (X ^ _) (C _),
    ← mul_assoc, ← map_mul, coeff_C_mul_X_pow]
  simp only [eq_comm (a := n)]

theorem liftedPiece_one (tree : Skeleton) (location : Option tree.Segment) (ξ : R) :
    tree.liftedPiece location ξ (fun _ => 1) =
      tree.piece location (C ξ) (fun v => X ^ tree.length v) := by
  simp [liftedPiece]

def subsetSums (tree : Skeleton) : Finset ℕ :=
  (univ : Finset tree.Segment).powerset.image (fun subset => ∑ v ∈ subset, tree.length v)

theorem subsetSums_card (tree : Skeleton) : tree.subsetSums.card ≤ 2 ^ tree.segmentCount := by
  unfold subsetSums
  apply card_image_le.trans
  rw [card_powerset, card_univ, segmentCount]

theorem level_mem_subsetSums (tree : Skeleton) (v : tree.Segment) :
    tree.level v ∈ tree.subsetSums :=
  mem_image.mpr ⟨tree.path v, mem_powerset.mpr (subset_univ _), rfl⟩

theorem piece_support_subset [Nontrivial R] (tree : Skeleton) (location : Option tree.Segment)
    (ξ : R) :
    (tree.piece location (C ξ) (fun v => X ^ tree.length v)).support ⊆ tree.subsetSums := by
  intro n present
  rw [← liftedPiece_one, Polynomial.mem_support_iff, liftedPiece_coeff] at present
  by_contra outside
  apply present
  apply sum_eq_zero
  intro term member
  exact (outside (mem_image.mpr ⟨term.support, mem_powerset.mpr (subset_univ _),
    (mem_filter.mp member).2⟩)).elim

/-- Transport one coefficient when all subsets giving its exponent have
the same rounded sum. Distinct subsets may cancel before or after rounding. -/
theorem rounded_coeff [Nontrivial R] (tree : Skeleton) (location : Option tree.Segment)
    (ξ x : R) (rounded : tree.Segment → ℕ) (n z : ℕ)
    (common : ∀ subset : Finset tree.Segment, (∑ v ∈ subset, tree.length v) = n →
      (∑ v ∈ subset, rounded v) = z) :
    (tree.liftedPiece location ξ (fun v => x ^ rounded v)).coeff n =
      x ^ z * (tree.piece location (C ξ) (fun v => X ^ tree.length v)).coeff n := by
  rw [← liftedPiece_one, liftedPiece_coeff, liftedPiece_coeff, mul_sum]
  apply sum_congr rfl
  intro term member
  rw [prod_pow_eq_pow_sum, common term.support (mem_filter.mp member).2, prod_const_one,
    mul_one, mul_comm]

/-! ### The first variation of independently weighted segments -/

theorem eval_liftedPiece (tree : Skeleton) (location : Option tree.Segment)
    (ξ : R) (weights : tree.Segment → R) :
    (tree.liftedPiece location ξ weights).eval 1 = tree.piece location ξ weights := by
  change evalRingHom 1 (tree.liftedPiece location ξ weights) = _
  rw [liftedPiece, map_piece]
  simp

theorem rounded_eval (tree : Skeleton) (rounded : tree.Segment → ℕ) :
    (tree.liftedPiece none (C X : ℚ[X][X]) (fun v => X ^ rounded v)).eval 1 =
      scaleBoundary (subtreePoly (tree.expandWith rounded)) := by
  rw [eval_liftedPiece, piece, scaled_expandWith]

/-- Each segment factor `weights v` has variation `rates v * weights v`.
This formula joins the contribution from the initial segment to the
product rule for its children, without dividing by any child polynomial. -/
def variation : (tree : Skeleton) → R → (tree.Segment → R) → (tree.Segment → R) → R
  | node _ _ _ _ children, ξ, weights, rates =>
    let values := fun i => (children i).weighted ξ (restrictTo children weights i)
    rates none * weights none * ((∏ i, values i) - ξ) +
      weights none * ∑ i, (∏ j ∈ univ.erase i, values j) *
        (children i).variation ξ (restrictTo children weights i) (restrictTo children rates i)

theorem variation_one (tree : Skeleton) (weights rates : tree.Segment → R) :
    tree.variation 1 weights rates = 0 := by
  induction tree with
  | node a positive c nonUnary children ih => simp [variation, weighted_one, ih]

theorem variation_add (tree : Skeleton) (ξ : R) (weights first second : tree.Segment → R) :
    tree.variation ξ weights (fun v => first v + second v) =
      tree.variation ξ weights first + tree.variation ξ weights second := by
  induction tree with
  | node a positive c nonUnary children ih =>
    have restrict (i : Fin c) :
        restrictTo children (fun v => first v + second v) i =
          fun v => restrictTo children first i v + restrictTo children second i v := rfl
    simp only [variation, restrict, ih, mul_add, sum_add_distrib]
    ring

theorem variation_mul (tree : Skeleton) (ξ : R) (weights rates : tree.Segment → R) (factor : R) :
    tree.variation ξ weights (fun v => factor * rates v) =
      factor * tree.variation ξ weights rates := by
  induction tree with
  | node a positive c nonUnary children ih =>
    have restrict (i : Fin c) :
        restrictTo children (fun v => factor * rates v) i =
          fun v => factor * restrictTo children rates i v := rfl
    simp only [variation, restrict, ih, mul_left_comm _ factor, ← mul_sum]
    ring

/-- The recursive variation computes an actual formal derivative for
any polynomial paths of the segment factors through the given values. -/
theorem derivative_weighted (tree : Skeleton) (ξ : R) (weights rates : tree.Segment → R)
    (curves : tree.Segment → R[X]) (base : ∀ v, (curves v).eval 1 = weights v)
    (slope : ∀ v, (derivative (curves v)).eval 1 = rates v * weights v) :
    (derivative (tree.weighted (C ξ) curves)).eval 1 = tree.variation ξ weights rates := by
  induction tree with
  | node a positive c nonUnary children ih =>
    have value (i : Fin c) :
        ((children i).weighted (C ξ) (restrictTo children curves i)).eval 1 =
          (children i).weighted ξ (restrictTo children weights i) := by
      change evalRingHom 1 ((children i).weighted (C ξ) (restrictTo children curves i)) = _
      rw [map_weighted]
      simp only [coe_evalRingHom, eval_C]
      congr 1
      funext v
      exact base (some ⟨i, v⟩)
    have changeAt (i : Fin c) :
        (derivative ((children i).weighted (C ξ) (restrictTo children curves i))).eval 1 =
          (children i).variation ξ (restrictTo children weights i) (restrictTo children rates i) :=
      ih i _ _ _ (fun v => base (some ⟨i, v⟩)) (fun v => slope (some ⟨i, v⟩))
    rw [weighted, variation]
    simp only [map_add, derivative_mul, derivative_sub, derivative_prod_finset,
      derivative_C, derivative_one, eval_add, eval_mul, eval_sub, eval_C, eval_zero,
      eval_finsetSum, eval_prod, base, slope, value, changeAt]
    ring

/-- In the two-length lift the rates are the original lengths even when
some rounded factors are one. -/
theorem lifted_derivative (tree : Skeleton) (ξ : R) (weights : tree.Segment → R) :
    (derivative (tree.liftedPiece none ξ weights)).eval 1 =
      tree.variation ξ weights (fun v => (tree.length v : R)) := by
  rw [liftedPiece, piece]
  apply tree.derivative_weighted
  · intro v
    simp
  · intro v
    simp [derivative_mul, derivative_X_pow]
    exact mul_comm _ _

theorem weighted_eval_zero (tree : Skeleton) (ξ : R) (rounded : tree.Segment → ℕ)
    (positive : 0 < rounded tree.top) :
    (tree.weighted (C ξ) (fun v => X ^ rounded v)).eval 0 = ξ := by
  cases tree with
  | node a ha c hc children =>
    rw [top] at positive
    rw [weighted, eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, zero_pow positive.ne',
      sub_zero, mul_one, eval_C, eval_mul, eval_pow, eval_X, zero_pow positive.ne', zero_mul,
      add_zero]

theorem variation_eval_zero (tree : Skeleton) (ξ : R) (rounded : tree.Segment → ℕ)
    (rates : tree.Segment → R[X]) (positive : 0 < rounded tree.top) :
    (tree.variation (C ξ) (fun v => X ^ rounded v) rates).eval 0 = 0 := by
  cases tree with
  | node a ha c hc children =>
    rw [top] at positive
    rw [variation]
    simp only [eval_add, eval_mul, eval_pow, eval_X, zero_pow positive.ne',
      zero_mul, mul_zero, add_zero]

/-- With positive rounded lengths, the coefficient at the initial rounded
length detects its rate. All child variations have zero constant term. -/
theorem variation_top_coeff (tree : Skeleton) (ξ : R) (rounded : tree.Segment → ℕ)
    (rates : tree.Segment → R) (positive : ∀ v, 0 < rounded v) :
    (tree.variation (C ξ) (fun v => X ^ rounded v) (fun v => C (rates v))).coeff
      (rounded tree.top) = rates tree.top * (ξ ^ tree.arity tree.top - ξ) := by
  cases tree with
  | node a ha c hc children =>
    have base (i : Fin c) :
        ((children i).weighted (C ξ)
          (restrictTo children (fun v => X ^ rounded v) i)).eval 0 = ξ :=
      (children i).weighted_eval_zero ξ (restrictTo children rounded i)
        (positive (some ⟨i, (children i).top⟩))
    have slope (i : Fin c) :
        ((children i).variation (C ξ) (restrictTo children (fun v => X ^ rounded v) i)
          (restrictTo children (fun v => C (rates v)) i)).eval 0 = 0 :=
      (children i).variation_eval_zero ξ (restrictTo children rounded i) _
        (positive (some ⟨i, (children i).top⟩))
    rw [variation, top, arity, mul_comm (C (rates none)) (X ^ _), mul_assoc,
      ← mul_add, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_prod, eval_finsetSum, base, slope,
      prod_const, card_univ, Fintype.card_fin, mul_zero, sum_const_zero, add_zero]

theorem variation_top_zero (tree : Skeleton) (rounded : tree.Segment → ℕ)
    (rates : tree.Segment → ℚ) (positive : ∀ v, 0 < rounded v)
    (zero : tree.variation (C X : ℚ[X][X]) (fun v => X ^ rounded v)
      (fun v => C (C (rates v))) = 0) :
    rates tree.top = 0 := by
  have leading := tree.variation_top_coeff (X : ℚ[X]) rounded (fun v => C (rates v)) positive
  rw [zero, coeff_zero] at leading
  have nonzero : (X : ℚ[X]) ^ tree.arity tree.top - X ≠ 0 := by
    intro equal
    have degree := congrArg natDegree (sub_eq_zero.mp equal)
    rw [natDegree_X_pow, natDegree_X] at degree
    exact tree.arity_ne_one tree.top degree
  exact C_eq_zero.mp ((mul_eq_zero.mp leading.symm).resolve_right nonzero)

end Skeleton
end Sidep.Bonsai
