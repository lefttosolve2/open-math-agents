import Mathlib

/-!
# Vizing's independence number conjecture for edge-chromatic critical graphs

Source: https://arxiv.org/abs/1805.05996 (Conjecture 1.1; Vizing 1968)
Credit: @tushargupta-hy

A finite simple graph `G` with maximum degree `Δ` is `Δ`-critical if it is
connected, has chromatic index `Δ + 1` (class 2), and `χ'(G - e) = Δ` for
every edge `e` (the source's wording; `Δ` is the maximum degree of `G`). The chromatic index is the chromatic
number of the line graph. Conjecture: every `Δ`-critical graph on `n`
vertices has independence number at most `n / 2`, stated as `2 * α ≤ n`.
-/

namespace OMA.S_vizing_independence_critical_graphs

theorem main : ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    G.lineGraph.chromaticNumber = ((G.maxDegree + 1 : ℕ) : ℕ∞) →
    (∀ e ∈ G.edgeSet,
      (G.deleteEdges {e}).lineGraph.chromaticNumber = (G.maxDegree : ℕ∞)) →
    2 * G.indepNum ≤ Fintype.card V := by
  sorry

end OMA.S_vizing_independence_critical_graphs
