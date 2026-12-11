import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Graham–Häggkvist conjecture: 2m-regular graphs decompose into copies of any tree with m edges

Source: https://arxiv.org/abs/2409.01981 (statement as recorded for this problem; originally
Graham and Häggkvist, see R. Häggkvist, Decompositions of complete bipartite graphs,
Surveys in Combinatorics 1989)
Credit: @ahmedeidmansy

Conjecture: if `T` is a tree with `m` edges and `G` is a finite `2m`-regular graph, then the edge
set of `G` can be partitioned into subgraphs isomorphic to `T`.

Reading chosen here:
* "graph" means a finite simple graph (`SimpleGraph` on a `Fintype`), for both `T` and `G`;
* `G` is `2m`-regular: every vertex has degree exactly `2 * m`;
* a decomposition is a family `H i` of subgraphs of `G`, each isomorphic to `T` (as a graph on
  its own vertex set), with pairwise disjoint edge sets whose union is all of `G.edgeSet`.
No connectivity is assumed for `G`, as in the source.
-/

namespace OMA.S_graham_haggkvist_conjecture

open SimpleGraph

/-- Graham–Häggkvist: a finite `2m`-regular graph has its edge set partitioned into copies of any
tree with `m` edges. -/
theorem main :
    ∀ (m : ℕ) (V : Type) [Fintype V] (T : SimpleGraph V), T.IsTree → T.edgeSet.ncard = m →
    ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
      G.IsRegularOfDegree (2 * m) →
      ∃ (ι : Type) (H : ι → G.Subgraph),
        (∀ i, Nonempty (T ≃g (H i).coe)) ∧
        (∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet) ∧
        (⋃ i, (H i).edgeSet) = G.edgeSet := by
  sorry

end OMA.S_graham_haggkvist_conjecture
