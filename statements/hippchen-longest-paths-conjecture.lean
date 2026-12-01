import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Card

/-!
# Hippchen's conjecture: two longest paths in a k-connected graph share k vertices

Source: https://arxiv.org/abs/2011.09061 (catalogue entry hippchen-longest-paths-conjecture)
Credit: @pix3l-p33p3r

Conjecture (T. Hippchen, Intersections of longest paths and cycles, M.S. thesis, Georgia State
University, 2008): if `G` is a `k`-connected graph, then any two longest paths of `G` have at
least `k` vertices in common. The complete bipartite graph `K_{k,2k+2}` shows this would be tight.

Conventions:
* Graphs are finite simple graphs (a Mathlib `SimpleGraph` on a `Fintype`).
* `k`-connected is the standard notion: more than `k` vertices, and deleting any set of fewer
  than `k` vertices leaves a connected graph. Mathlib has no vertex-connectivity notion, so it is
  defined here. The source puts no restriction on `k`, so neither does `main`; for `k = 0` the
  conclusion is trivial.
* A path is a walk `P` with `P.IsPath`; it is longest if no path of `G` is longer, as in
  `opg-do-any-three-longest-paths-in-a-connected-graph-have-a-vertex-in-common`.
* The vertex set of a path is the set of vertices of its support. Two paths have at least `k`
  vertices in common when the intersection of their vertex sets has at least `k` elements.
  The two longest paths need not be distinct.
-/

namespace OMA.S_hippchen_longest_paths_conjecture

/-- `G` is `k`-connected: it has more than `k` vertices and stays connected after deleting any
set of fewer than `k` vertices. -/
def IsKConnected {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce (↑S : Set V)ᶜ).Connected

/-- `P` is a longest path of `G`. -/
def IsLongestPath {V : Type} {G : SimpleGraph V} {a b : V} (P : G.Walk a b) : Prop :=
  P.IsPath ∧ ∀ (c d : V) (Q : G.Walk c d), Q.IsPath → Q.length ≤ P.length

/-- Hippchen's conjecture: any two longest paths of a `k`-connected graph have at least `k`
vertices in common. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    IsKConnected G k → ∀ (a b c d : V) (P : G.Walk a b) (Q : G.Walk c d),
      IsLongestPath P → IsLongestPath Q →
      k ≤ (P.support.toFinset ∩ Q.support.toFinset).card := by
  sorry

end OMA.S_hippchen_longest_paths_conjecture
