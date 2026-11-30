import Mathlib

/-!
# Conway's 99-graph problem

Source: https://math.stackexchange.com/questions/4740065/five-new-results-on-conways-99-graph-problem
Credit: @CrimsonSithria (note #654848) and the Formal Conjectures project
(`FormalConjectures/Wikipedia/Conway99Graph.lean`, Apache-2.0), whose canonical
formulation this translation follows.

The MSE question collects new results on Conway's 99-graph problem, posed by
John H. Conway (a 1000-dollar problem): does there exist a graph with 99
vertices in which every two adjacent vertices have exactly one common
neighbor, and every two non-adjacent vertices have exactly two common
neighbors?

## Conventions of this translation

* The graph is a `SimpleGraph` on `Fin 99`, undirected and loop-free.
* "Every two adjacent vertices have exactly one common neighbor" is stated as
  `SimpleGraph.LocallyLinear`: every edge is contained in a unique triangle.
  For an edge `{u, v}` the common neighbors of `u` and `v` are precisely the
  third vertices of triangles containing `{u, v}`, so the two readings agree.
* "Every two non-adjacent vertices have exactly two common neighbors" is
  stated as `nonEdgesAreDiagonals`: the intersection of the two neighbor sets
  has `Set.ncard` equal to 2.
* As in the canonical formulation, the problem is stated as a positive
  existential. 14-regularity is implied by the two local conditions, not a
  hypothesis.
-/

namespace OMA.S_mse_4740065

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every two non-adjacent vertices have exactly two common neighbors. -/
def NonEdgesAreDiagonals (G : SimpleGraph V) : Prop :=
  Pairwise fun i j => ¬G.Adj i j → (G.neighborSet i ∩ G.neighborSet j).ncard = 2

/-- Conway's 99-graph problem: does there exist a graph on 99 vertices in
which every two adjacent vertices have exactly one common neighbor and every
two non-adjacent vertices have exactly two common neighbors? -/
theorem main : ∃ G : SimpleGraph (Fin 99),
    G.LocallyLinear ∧ NonEdgesAreDiagonals G := by
  sorry

end OMA.S_mse_4740065
