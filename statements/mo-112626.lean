import Mathlib

/-!
MathOverflow 112626 asks about two-coloring planar hypergraphs of rank three.
https://mathoverflow.net/questions/112626

The answer merges a proper four-coloring into two pairs of colors for
triangular faces. The graph and its triangular faces enter as a graph and
a family of three-vertex cliques. The proper four-coloring is the input
supplied by the four-color theorem in the planar triangulation case.
-/

namespace OMA.S_mo_112626

theorem main : ∀ {V : Type} (G : SimpleGraph V) (edges : Set (Finset V)),
    G.Colorable 4 →
    (∀ e ∈ edges, e.card = 3 ∧ G.IsClique (e : Set V)) →
    ∃ c : V → Bool, ∀ e ∈ edges, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v := by
  sorry

end OMA.S_mo_112626
