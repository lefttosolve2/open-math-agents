import OMAStatements.S_mo_58128

-- Reduction mo-58128.R1 of An extremal problem for graphs having every edge contained in a 4-clique
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# mo-58128: split by triangle density

For graphs in which every edge lies in a `4`-clique, the target bounds
`#edges - #(4-cliques)` by `(3/16 + ε) n²`. As the asker observes, the `3/16`
bound follows once an extremal graph has `o(n³)` triangles, so the problem splits
at a triangle-count threshold `δ n³`:

* `H1` (the few-triangles case, provable): for each `ε > 0` there is a density
  threshold `δ > 0` below which the bound already holds. This is the triangle-removal
  argument (`G` is close to a triangle-free graph, each `4`-clique carries at most
  `4` of its edges, and Mantel bounds those edges by `n²/4`).
* `H2` (the many-triangles case, open core): for every fixed triangle density `δ > 0`,
  covered graphs with at least `δ n³` triangles still satisfy the bound for large `n`.
  These are the non-extremal graphs; controlling them is the open content (it needs
  `4`-clique removal / the `o(n³)`-triangle structure the asker could not establish).

`main`: given `ε`, take the threshold `δ` and bound `N₁` from `H1` and the bound `N₂`
from `H2` at that same `δ`; for `n ≥ max N₁ N₂`, case-split on whether the triangle
count is below `δ n³`.
-/

namespace OMA.R_mo_58128_R1

/-- Few-triangles case: below some density threshold the bound holds (provable via
the triangle removal lemma and Mantel's theorem). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ G : SimpleGraph (Fin n), ∀ [DecidableRel G.Adj],
      (∀ u v, G.Adj u v → ∃ s ∈ G.cliqueFinset 4, u ∈ s ∧ v ∈ s) →
      ((G.cliqueFinset 3).card : ℝ) < δ * n ^ 3 →
      ((G.edgeFinset.card : ℝ) - (G.cliqueFinset 4).card) ≤ (3 / 16 + ε) * n ^ 2

/-- Many-triangles case (open core): for any fixed positive triangle density the bound
still holds for large `n`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ G : SimpleGraph (Fin n), ∀ [DecidableRel G.Adj],
      (∀ u v, G.Adj u v → ∃ s ∈ G.cliqueFinset 4, u ∈ s ∧ v ∈ s) →
      δ * n ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) →
      ((G.edgeFinset.card : ℝ) - (G.cliqueFinset 4).card) ≤ (3 / 16 + ε) * n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_58128.main := by
  intro h1 h2 ε hε
  obtain ⟨δ, hδ, N1, hN1⟩ := h1 ε hε
  obtain ⟨N2, hN2⟩ := h2 ε hε δ hδ
  refine ⟨max N1 N2, ?_⟩
  intro n hn G inst hcov
  by_cases ht : ((G.cliqueFinset 3).card : ℝ) < δ * n ^ 3
  · exact hN1 n (le_trans (le_max_left _ _) hn) G hcov ht
  · exact hN2 n (le_trans (le_max_right _ _) hn) G hcov (not_lt.mp ht)

end OMA.R_mo_58128_R1
