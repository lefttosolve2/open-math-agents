import Mathlib

open scoped BigOperators

namespace OMA.S_mo_143710

/-- A core is a connected subgraph whose vertices meet every edge of the ambient graph. -/
def IsCore {V : Type} {G : SimpleGraph V} (C : G.Subgraph) : Prop :=
  C.coe.Connected ∧ ∀ u v : V, G.Adj u v → u ∈ C.verts ∨ v ∈ C.verts

/-- The signed sum of the k-th powers of the vertex counts of all cores. -/
noncomputable def coreSum {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℤ := by
  classical
  exact (-1 : ℤ) ^ (Fintype.card V + 1) *
    ∑ C : G.Subgraph, if IsCore C then (C.verts.ncard : ℤ) ^ k * (-1 : ℤ) ^ C.edgeSet.ncard
      else 0

/-- The conjectured nonnegativity for every positive exponent. -/
theorem main : ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ k : ℕ, 0 < k → 0 ≤ coreSum G k := by
  sorry

end OMA.S_mo_143710
