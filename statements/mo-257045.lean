import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Even cycles in cage graphs of even girth

A (ν, g)-cage graph is a ν-regular finite simple graph of girth g with the minimum
possible number of vertices. Is it true that every cage graph with even girth g
contains cycles of every even length between g and its number of vertices?

Source: https://mathoverflow.net/questions/257045
-/

namespace OMA.S_mo_257045

/-- A finite simple graph G on V is a (ν, g)-cage if it is ν-regular, has girth g,
and no ν-regular simple graph on fewer vertices has girth g. -/
def IsCage {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (ν g : ℕ) : Prop :=
  G.IsRegularOfDegree ν ∧
  G.girth = g ∧
  ∀ (n : ℕ), n < Fintype.card V →
    ¬ ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      H.IsRegularOfDegree ν ∧ H.girth = g

/-- Every cage graph of even girth g contains cycles of every even length k with g ≤ k ≤ |V|. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (ν g : ℕ),
      IsCage G ν g → Even g →
        ∀ k : ℕ, Even k → g ≤ k → k ≤ Fintype.card V →
          ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = k := by
  sorry

end OMA.S_mo_257045
