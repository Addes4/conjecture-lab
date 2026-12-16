module

public import Quota.Counts
public import Quota.Planar
public import Quota.Subcubic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Cross-check the paper's statements using the actual finite graphs and their
neighbour sets. Planarity is witnessed by paths embedded in the real plane. -/

@[expose] public section

namespace Sidep.Quota

theorem Witness.max_degree : Witness.graph.maxDegree = 5 := by
  apply le_antisymm (Witness.graph.maxDegree_le_of_forall_degree_le 5 Witness.degreeBound)
  have five : Witness.graph.degree 2 = 5 := by
    rw [← Witness.graph.card_neighborFinset_eq_degree, Witness.neighbors]
    decide +kernel
  exact five.symm.le.trans (Witness.graph.degree_le_maxDegree 2)

theorem Witness.theorem_one :
    Witness.graph.maxDegree = 5 ∧ Witness.region.card = 9 ∧
    attainable (weaklyExternal Witness.graph) Witness.region 4 4 ∧
    attainable (weaklyExternal Witness.graph) Witness.region 4 6 ∧
    ¬ attainable (weaklyExternal Witness.graph) Witness.region 4 5 :=
  ⟨Witness.max_degree, Witness.counterexample.2.1, Witness.four, Witness.six, Witness.not_five⟩

namespace Prism

variable {r : ℕ}

theorem graph_connected (hr : 3 ≤ r) : (graph r).Connected := by
  obtain ⟨inhabited, paths⟩ := connected hr
  exact { preconnected := fun u v => (SimpleGraph.reachable_iff_reflTransGen u v).mpr (paths u v)
          nonempty := inhabited }

/-- Theorem 3, with the actual region, two attainable sizes and the missing size. -/
theorem theorem_three (hr : 4 ≤ r) (even : Even r) :
    Fintype.card (Vertex r) = 6 * r ∧
    (graph r).Connected ∧ Planar (graph r) ∧ (graph r).IsBipartite ∧
    (∀ v, (graph r).degree v = 2 ∨ (graph r).degree v = 4) ∧
    (graph r).maxDegree = 4 ∧ (region r).card = 4 * r ∧
    (region r).card / 2 = 2 * r ∧
    attainable (weaklyExternal (graph r)) (region r) (2 * r) (2 * r) ∧
    attainable (weaklyExternal (graph r)) (region r) (2 * r) (2 * r + 2) ∧
    ¬ attainable (weaklyExternal (graph r)) (region r) (2 * r) (2 * r + 1) ∧
    ¬ interval (attainable (weaklyExternal (graph r)) (region r) (2 * r)) := by
  have enough : 3 ≤ r := by omega
  exact ⟨order r, graph_connected enough, planar hr, bipartite even, degrees enough,
    max_degree enough, region_card enough, quota enough, lower_endpoint enough,
    upper_endpoint enough, forbidden enough, gap enough⟩

end Prism

/-- A counterexample of exactly the specified maximum degree. -/
def counterexampleDegree (d : ℕ) : Prop :=
  ∃ (V : Type) (finite : Fintype V) (dec : DecidableEq V)
    (graph : SimpleGraph V) (edges : DecidableRel graph.Adj),
    let _ := finite
    let _ := dec
    let _ := edges
    graph.maxDegree = d ∧ ¬ allQuotas (weaklyExternal graph)

/-- Sharpness in Theorem 4. No order or connectivity hypothesis is imposed. -/
theorem sharp_degree : IsLeast {d | counterexampleDegree d} 4 := by
  constructor
  · refine ⟨Prism.Vertex 4, inferInstance, inferInstance, Prism.graph 4, inferInstance,
      Prism.max_degree (by decide), ?_⟩
    intro every
    exact Prism.gap (r := 4) (by decide)
      (every (Prism.region 4) (2 * 4) (Prism.quota (by decide)).le)
  · rintro d ⟨V, finite, dec, graph, edges, maximum, failed⟩
    let _ := finite
    let _ := dec
    let _ := edges
    by_contra! smaller
    apply failed
    apply subcubic_all_quotas
    intro v
    exact (graph.degree_le_maxDegree v).trans (by omega)

#print axioms Witness.max_degree
#print axioms Witness.theorem_one
#print axioms Prism.theorem_three
#print axioms subcubic_all_quotas
#print axioms sharp_degree

end Sidep.Quota
