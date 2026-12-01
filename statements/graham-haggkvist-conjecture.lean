import Mathlib

/-!
# The Graham-Häggkvist conjecture

Source: https://arxiv.org/abs/2607.16356
Credit: @crapimge

Conjecture (R. L. Graham and R. Häggkvist): if T is a tree with m edges and G is a 2m-regular finite
graph, then the edge set of G can be decomposed into subgraphs isomorphic to T. Since a 2m-regular
graph on n vertices has m n edges and T has m edges, such a decomposition has exactly n parts.

Conventions:
* T is a simple graph on a finite vertex type W and is a tree (connected and acyclic); its number of
  edges is m.
* G is a simple graph on a finite vertex type V that is regular of degree 2 * m, in the sense of
  SimpleGraph.IsRegularOfDegree.
* A part of the decomposition is a subgraph of G, and a subgraph is isomorphic to T when its own
  vertex-and-edge structure, SimpleGraph.Subgraph.coe, is isomorphic to T as a graph (an isomorphism
  of graphs on possibly different vertex types).
* The parts are indexed by the vertices of G, which is the number of parts forced by the edge count,
  and they partition the edge set of G: every edge of G lies in exactly one part.
-/

namespace OMA.S_graham_haggkvist_conjecture

/-- Every 2m-regular finite graph has its edge set decomposed into copies of any fixed tree with m
edges. -/
theorem main :
    ∀ (W : Type) [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]
      (m : ℕ),
      T.IsTree →
        T.edgeFinset.card = m →
          ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
            G.IsRegularOfDegree (2 * m) →
              ∃ c : Fin (Fintype.card V) → G.Subgraph,
                (∀ i, Nonempty ((c i).coe ≃g T)) ∧
                  ∀ e : Sym2 V, e ∈ G.edgeSet → ∃! i, e ∈ (c i).edgeSet := by
  sorry

end OMA.S_graham_haggkvist_conjecture
