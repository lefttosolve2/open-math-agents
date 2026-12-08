import Mathlib

/-!
# Can we get rid of this test function?
Source: https://mathoverflow.net/questions/281354
The asker has a real function `f` on a ball `B` of `R^N` (`N ≥ 2`) and a constant `M > 0` such that
for every `x ∈ B`, every `R > 0` with `closedBall x R ⊆ B`, every `0 < r < R` and every smooth
non-negative `φ` supported in `ball x R` and equal to `1` on `closedBall x r`,
`|f x| ≤ M * max |Δφ|`.  The question: does it follow that `f` is locally bounded on `B`?
The claim below answers yes: `f` is bounded on every compact subset of `B`.
-/

namespace OMA.S_mo_281354

open Metric Laplacian

theorem main : ∀ (N : ℕ), 2 ≤ N → ∀ (c : EuclideanSpace ℝ (Fin N)) (ρ : ℝ), 0 < ρ →
    ∀ (f : EuclideanSpace ℝ (Fin N) → ℝ) (M : ℝ), 0 < M →
    (∀ x ∈ ball c ρ, ∀ R : ℝ, 0 < R → closedBall x R ⊆ ball c ρ → ∀ r : ℝ, 0 < r → r < R →
      ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → (∀ y, 0 ≤ φ y) →
        tsupport φ ⊆ ball x R → (∀ y ∈ closedBall x r, φ y = 1) →
        |f x| ≤ M * ⨆ y, |(Δ φ) y|) →
    ∀ K : Set (EuclideanSpace ℝ (Fin N)), K ⊆ ball c ρ → IsCompact K →
      ∃ C : ℝ, ∀ x ∈ K, |f x| ≤ C := by
  sorry

end OMA.S_mo_281354
