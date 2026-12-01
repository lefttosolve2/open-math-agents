import Mathlib

/-!
# Hippchen's conjecture: two longest paths in a `k`-connected graph share `k` vertices

Reference: T. Hippchen, *Intersections of longest paths and cycles*, M.S. thesis, Georgia State
University, 2008. See also E.-K. Cho, I. Choi, B. Park, *Improvements on Hippchen's Conjecture*,
arXiv:2011.09061.

Hippchen's conjecture: if `G` is a `k`-connected graph, then any two longest paths of `G` have at
least `k` vertices in common. (The complete bipartite graph `K_{k,2k+2}` shows that the bound is
sharp.)

How the statement is encoded:

* `G` is a finite simple graph, `V` finite, as in the source ("a `k`-connected graph on `n`
  vertices").
* `IsKVertexConnected G k` is the standard notion: `G` has more than `k` vertices, and deleting any
  set of fewer than `k` vertices leaves a connected graph. Mathlib has no vertex-connectivity
  predicate at this pin, so it is spelled out here.
* A path is a simple walk, and it is longest when its length (number of edges) is at least that of
  every other simple walk of `G`; the vertices of a path `p` are `p.support`.
* The conclusion counts the vertices that lie on both paths, endpoints included.

The conjecture is due to Thomas Hippchen; this file only states it.
-/

namespace OMA.S_hippchen_longest_paths_conjecture

open SimpleGraph

/-- `G` is `k`-vertex-connected: `G` has more than `k` vertices, and deleting any set of fewer than
`k` vertices leaves a connected graph. -/
def IsKVertexConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

/-- `p` is a path of `G` of maximum length among all paths of `G`. -/
def IsLongestPath {V : Type*} (G : SimpleGraph V) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ {u' v' : V} (q : G.Walk u' v'), q.IsPath → q.length ≤ p.length

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
      1 ≤ k → IsKVertexConnected G k →
      ∀ {u v u' v' : V} (p : G.Walk u v) (q : G.Walk u' v'),
        IsLongestPath G p → IsLongestPath G q →
        k ≤ (p.support.toFinset ∩ q.support.toFinset).card := by
  sorry

end OMA.S_hippchen_longest_paths_conjecture
