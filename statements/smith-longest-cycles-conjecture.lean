import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Card

/-!
# Smith's conjecture: two longest cycles in a k-connected graph share k vertices

Source: https://arxiv.org/abs/2609.20724 (catalogue entry smith-longest-cycles-conjecture)
Credit: @pix3l-p33p3r

Conjecture (S. Smith; recorded by M. Grötschel, On intersections of longest cycles, in Graph
Theory and Combinatorics, Academic Press 1984): for every `k ≥ 2`, any two longest cycles of a
`k`-connected graph have at least `k` vertices in common. The complete bipartite graph
`K_{k,n-k}` with `n ≥ 3k` shows that the bound is sharp.

Conventions:
* Graphs are finite simple graphs (a Mathlib `SimpleGraph` on a `Fintype`).
* `k`-connected is the standard notion, as in `opg-chords-of-longest-cycles`: more than `k`
  vertices, and deleting any set of fewer than `k` vertices leaves a connected graph. Mathlib has
  no vertex-connectivity notion, so it is defined here.
* A cycle is a closed walk `C` with `C.IsCycle`; it is longest if no cycle of `G` is longer.
* The vertex set of a cycle is the set of vertices of its support. Two cycles have at least `k`
  vertices in common when the intersection of their vertex sets has at least `k` elements.
  The two longest cycles need not be distinct.
-/

namespace OMA.S_smith_longest_cycles_conjecture

/-- `G` is `k`-connected: it has more than `k` vertices and stays connected after deleting any
set of fewer than `k` vertices. -/
def IsKConnected {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce (↑S : Set V)ᶜ).Connected

/-- `C` is a longest cycle of `G`. -/
def IsLongestCycle {V : Type} {G : SimpleGraph V} {u : V} (C : G.Walk u u) : Prop :=
  C.IsCycle ∧ ∀ (v : V) (D : G.Walk v v), D.IsCycle → D.length ≤ C.length

/-- Smith's conjecture: for `k ≥ 2`, any two longest cycles of a `k`-connected graph have at
least `k` vertices in common. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ), 2 ≤ k →
    IsKConnected G k → ∀ (u v : V) (C : G.Walk u u) (D : G.Walk v v),
      IsLongestCycle C → IsLongestCycle D →
      k ≤ (C.support.toFinset ∩ D.support.toFinset).card := by
  sorry

end OMA.S_smith_longest_cycles_conjecture
