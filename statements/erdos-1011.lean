import Mathlib

/-!
# Erdős Problem 1011

Source: https://www.erdosproblems.com/1011
Original source: https://www.renyi.hu/~p_erdos/1971-25.pdf (p. 98, item 3)
Credit: @neoKMS0

Determine the least edge count that forces a triangle in every `n`-vertex
simple graph of chromatic number at least `r`.

`main` states four results about the threshold: Mantel's formula for `n ≥ 2`,
the Erdős–Gallai formula for `n ≥ 5`, the four-colour formula in the revised
preprint for `n ≥ 90`, and Simonovits's fixed-`r` estimate. The general exact
values are the open question.

Erdős–Gallai: https://www.renyi.hu/~p_erdos/1962-09.pdf (Lemma 1 and sharpness example)
Ren, Wang, Wang, and Yang: https://arxiv.org/abs/2404.07486v2 (Theorem 1.4)
Simonovits: https://static.renyi.hu/~miki/SimSymmDM.pdf (Theorem 2.7)
-/

namespace OMA.S_erdos_1011

open Filter

/-- The edge counts at or above which a graph with chromatic number at least `r`
must contain a triangle. -/
def forcingThresholds (r n : ℕ) : Set ℕ :=
  {m | ∀ G : SimpleGraph (Fin n), m ≤ G.edgeSet.ncard →
    (r : ℕ∞) ≤ G.chromaticNumber → ¬ G.CliqueFree 3}

/-- The least triangle-forcing edge count. It is zero if the graph class has
no triangle-free member. -/
noncomputable def f (r n : ℕ) : ℕ := sInf (forcingThresholds r n)

/-- The fewest vertex deletions that can make `G` bipartite. -/
noncomputable def bipartiteDeletionNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset (Fin n), S.card = m ∧ (G.induce (↑S : Set (Fin n))ᶜ).Colorable 2}

/-- The minimum bipartite deletion number among triangle-free graphs with
chromatic number at least `r`, across all finite orders. -/
noncomputable def g (r : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.CliqueFree 3 ∧ (r : ℕ∞) ≤ G.chromaticNumber ∧ bipartiteDeletionNumber G = m}

/-- Exact thresholds in three cases and the bounded-error estimate for fixed `r`. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → f 2 n = n ^ 2 / 4 + 1) ∧
    (∀ n : ℕ, 5 ≤ n → f 3 n = (n - 1) ^ 2 / 4 + 2) ∧
    (∀ n : ℕ, 90 ≤ n → f 4 n = (n - 3) ^ 2 / 4 + 6) ∧
    (∀ r : ℕ, 2 ≤ r → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |(f r n : ℝ) - ((n : ℝ) ^ 2 / 4 - (g r : ℝ) * (n : ℝ) / 2)| ≤ C) := by
  sorry

end OMA.S_erdos_1011
