import Mathlib

/-!
# Hippchen's conjecture: two longest paths in a k-connected graph share k vertices

Source: https://arxiv.org/abs/2011.09061
Credit: @haplesswanderer

Source text (Cho, Choi and Park, "Improvements on Hippchen's Conjecture",
arXiv:2011.09061, abstract; conjecture due to T. Hippchen, "Intersections of longest
paths and cycles", M.S. thesis, Georgia State University, 2008):

  "Let G be a k-connected graph on n vertices. Hippchen's Conjecture states that two
  longest paths in G share at least k vertices."

Formalization notes:
* Graphs are finite simple graphs (`SimpleGraph V` with `Fintype V`), the standard
  setting for this conjecture; "on n vertices" just names n = |V|, which only enters
  the partial results (k ≥ (n+2)/5), not the conjecture itself.
* `k`-connected is the standard vertex-connectivity statement for finite graphs
  (κ(G) ≥ k): more than k vertices, and deleting any set of fewer than k vertices
  leaves a connected graph. Mathlib has no NConnected yet, so it is spelled out as
  `IsKConnected` below.
* k ranges over positive naturals, as in "k-connected" in the literature.
* A "path" is a simple path (`Walk.IsPath`, i.e. a walk with no repeated vertex), a
  "longest path" one of maximum length among all paths of G, and two paths "share"
  the vertices in the intersection of their supports.
-/

namespace OMA.S_hippchen_longest_paths_conjecture

open SimpleGraph Finset

/-- A finite graph `G` on `V` is `k`-connected: it has more than `k` vertices, and
removing any fewer than `k` vertices leaves it connected. This is the standard
κ(G) ≥ k for finite graphs; Mathlib lacks it, so it is defined here. Removing `S`
is the induced subgraph `G.induce Sᶜ` on the complement of `S`. -/
def IsKConnected {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧
    ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

/-- `p` is a longest path of `G` among the simple paths of `G`. -/
def IsLongestPath {V : Type} (G : SimpleGraph V) {u v : V}
    (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ {u' v' : V} (p' : G.Walk u' v'), p'.IsPath → p'.length ≤ p.length

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ), 1 ≤ k → IsKConnected G k →
    ∀ {u v w x : V} (p : G.Walk u v) (q : G.Walk w x),
    IsLongestPath G p → IsLongestPath G q →
    k ≤ (p.support.toFinset ∩ q.support.toFinset).card := by
  sorry

end OMA.S_hippchen_longest_paths_conjecture
