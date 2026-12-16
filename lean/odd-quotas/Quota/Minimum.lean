module

public import Quota.Minimum.Realize
public import Quota.Minimum.Case3x0
public import Quota.Minimum.Case4x0
public import Quota.Minimum.Case5x0
public import Quota.Minimum.Case6x0
public import Quota.Minimum.Case7x0
public import Quota.Minimum.Case8x0
public import Quota.Minimum.Case9x0
public import Quota.Minimum.Case10x0
public import Quota.Minimum.Case11x0
public import Quota.Minimum.Case12x0
public import Quota.Minimum.Case4x1
public import Quota.Minimum.Case5x1
public import Quota.Minimum.Case6x1
public import Quota.Minimum.Case7x1
public import Quota.Minimum.Case8x1
public import Quota.Minimum.Case9x1
public import Quota.Minimum.Case10x1
public import Quota.Minimum.Case11x1
public import Quota.Minimum.Case4x2
public import Quota.Minimum.Case5x2
public import Quota.Minimum.Case6x2
public import Quota.Minimum.Case7x2
public import Quota.Minimum.Case8x2
public import Quota.Minimum.Case9x2
public import Quota.Minimum.Case10x2
public import Quota.Minimum.Case5x3
public import Quota.Minimum.Case6x3
public import Quota.Minimum.Case7x3
public import Quota.Minimum.Case8x3
public import Quota.Minimum.Case9x3
public import Quota.Minimum.Case6x4
public import Quota.Minimum.Case7x4
public import Quota.Minimum.Case8x4
public import Quota.Minimum.Case7x5

/-!
# Thirteen is the first order with an eligible quota gap

`through_twelve` applies to an arbitrary finite vertex type. In particular
there is no connectedness, positive minimum degree or nonempty region
hypothesis. `minimum_order` combines the resulting lower bound with the
explicit witness in `Quota`.

The finite calculation covers ordered cuts, not a file of graph
representatives. See `Quota/Minimum/` for the soundness proofs and hints.
-/

@[expose] public section

namespace Sidep.Quota.Minimum

/-- Exhaust the size pairs of `Tests`. The central argument already
excludes smaller sides of size zero or one in a missing bisection. -/
theorem complete (a b : ℕ) (small : a+b ≤ 12)
    (required : (a = b+2 ∧ 2 ≤ b) ∨ b+3 ≤ a) : Complete a b := by
  have sides : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
  rcases sides with rfl | rfl | rfl | rfl | rfl | rfl
  · have sizes : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨
        a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 := by omega
    rcases sizes with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked3x0
    · exact checked4x0
    · exact checked5x0
    · exact checked6x0
    · exact checked7x0
    · exact checked8x0
    · exact checked9x0
    · exact checked10x0
    · exact checked11x0
    · exact checked12x0
  · have sizes : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨
        a = 10 ∨ a = 11 := by omega
    rcases sizes with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked4x1
    · exact checked5x1
    · exact checked6x1
    · exact checked7x1
    · exact checked8x1
    · exact checked9x1
    · exact checked10x1
    · exact checked11x1
  · have sizes : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by omega
    rcases sizes with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked4x2
    · exact checked5x2
    · exact checked6x2
    · exact checked7x2
    · exact checked8x2
    · exact checked9x2
    · exact checked10x2
  · have sizes : a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by omega
    rcases sizes with rfl | rfl | rfl | rfl | rfl
    · exact checked5x3
    · exact checked6x3
    · exact checked7x3
    · exact checked8x3
    · exact checked9x3
  · have sizes : a = 6 ∨ a = 7 ∨ a = 8 := by omega
    rcases sizes with rfl | rfl | rfl
    · exact checked6x4
    · exact checked7x4
    · exact checked8x4
  · have : a = 7 := by omega
    exact this.symm ▸ checked7x5

theorem through_twelve {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (bound : ∀ v, G.degree v ≤ 5) (small : Fintype.card V ≤ 12) :
    allQuotas (weaklyExternal G) :=
  all_of_complete G bound small complete

theorem lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (bound : ∀ v, G.degree v ≤ 5) (gap : ¬ allQuotas (weaklyExternal G)) :
    13 ≤ Fintype.card V := by
  by_contra smaller
  exact gap (through_twelve G bound (by omega))

def counterexampleOrder (n : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (edges : DecidableRel G.Adj),
    letI := edges
    (∀ v, G.degree v ≤ 5) ∧ ¬ allQuotas (weaklyExternal G)

theorem minimum_order : IsLeast {n | counterexampleOrder n} 13 := by
  constructor
  · refine ⟨Witness.graph, inferInstance, Witness.degreeBound, ?_⟩
    intro universal
    exact Witness.counterexample.2.2.2 (universal Witness.region 4 (by decide))
  · rintro n ⟨G, edges, bound, gap⟩
    simpa using @lower_bound (Fin n) inferInstance inferInstance G edges bound gap

#print axioms through_twelve
#print axioms minimum_order

end Sidep.Quota.Minimum
