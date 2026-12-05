import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Directed cage graphs

Source: Erel Segal-Halevi, https://mathoverflow.net/questions/248003/directed-cage-graphs
Credit: @JJYYY-JJY

The discussion asks whether a digraph of constant outdegree two can have
fewer vertices than a smallest 4-regular undirected graph of the same girth.
Girth is measured after forgetting edge directions. The author explains
that opposite arcs form a cycle of length two, so for girth at least three
the adjacency relation is asymmetric. Indegree can vary by vertex.
-/

namespace OMA.S_mo_248003

/-- Minimum order among digraphs of outdegree two and undirected girth `g`, for `g ≥ 3`. -/
noncomputable def directedCageOrder (g : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ D : Digraph (Fin n),
    (∀ v w, D.Adj v w → ¬ D.Adj w v) ∧
    (∀ v, {w | D.Adj v w}.ncard = 2) ∧
    D.toSimpleGraphInclusive.egirth = g), (n : ℕ∞)

/-- Minimum order of a 4-regular simple graph with girth `g`. -/
noncomputable def regularCageOrder (g : ℕ) : ℕ∞ := by
  classical
  exact ⨅ (n : ℕ) (_ : ∃ G : SimpleGraph (Fin n),
    G.IsRegularOfDegree 4 ∧ G.egirth = g), (n : ℕ∞)

/-- Do the two minimum orders agree for every girth of at least three? -/
theorem main : ∀ g : ℕ, 3 ≤ g → directedCageOrder g = regularCageOrder g := by
  sorry

end OMA.S_mo_248003
