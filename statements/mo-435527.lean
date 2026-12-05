import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# MathOverflow 435527: Vertex-dependent bounds for large regular pairs in bipartite graphs

Or Meir (`https://mathoverflow.net/questions/435527`) asks whether every bipartite graph with `n`
vertices on each side contains an `ε`-regular pair `(X, Y)` whose sides each have size at least
`n / (poly(1 / ε) * poly(log n))`.
-/

namespace OMA.S_mo_435527

/-- The edge density `|(X × Y) ∩ E| / (|X| * |Y|)` between vertex subsets `X` and `Y` of an
`(n, n)`-bipartite graph with edge set `E`. -/
noncomputable def edgeDensity {n : ℕ} (E : Finset (Fin n × Fin n))
    (X Y : Finset (Fin n)) : ℝ :=
  (((X ×ˢ Y).filter (· ∈ E)).card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))

/-- A pair `(X, Y)` of nonempty vertex subsets is `ε`-regular in `E` if
`|d(A, B) - d(X, Y)| < ε` for all nonempty subsets `A ⊆ X` and `B ⊆ Y` satisfying
`|A| ≥ ε * |X|` and `|B| ≥ ε * |Y|`. -/
def IsEpsRegular {n : ℕ} (E : Finset (Fin n × Fin n)) (ε : ℝ)
    (X Y : Finset (Fin n)) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧
    ∀ A ⊆ X, ∀ B ⊆ Y, A.Nonempty → B.Nonempty →
      ε * (X.card : ℝ) ≤ (A.card : ℝ) → ε * (Y.card : ℝ) ≤ (B.card : ℝ) →
        |edgeDensity E A B - edgeDensity E X Y| < ε

/-- Existence of constants `κ > 0`, `A ≥ 0`, `B ≥ 0`, and `N₀ ≥ 2` such that for every `n ≥ N₀`
and every `ε ∈ (0, 1 / 2)`, every `(n, n)`-bipartite graph contains an `ε`-regular pair `(X, Y)`
with at least `κ * n / ((1 / ε) ^ A * (log n) ^ B)` vertices on each side. -/
theorem main :
    ∃ (κ A B : ℝ) (N₀ : ℕ), 0 < κ ∧ 0 ≤ A ∧ 0 ≤ B ∧ 2 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∀ E : Finset (Fin n × Fin n),
          ∃ X Y : Finset (Fin n),
            IsEpsRegular E ε X Y ∧
            κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) ≤ (X.card : ℝ) ∧
            κ * (n : ℝ) / ((1 / ε) ^ A * (Real.log (n : ℝ)) ^ B) ≤ (Y.card : ℝ) := by
  sorry

end OMA.S_mo_435527
