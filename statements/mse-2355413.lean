import Mathlib

/-!
# x₀ > 0, xₙ₊₁ = xₙ + 1/xₙ diverges to +∞

The question: does the sequence `xₙ₊₁ = xₙ + xₙ⁻¹` with `x₁ > 0` converge? It does not: it tends to `+∞`. Indexed from `0` here. The terms stay positive, increase, and `xₙ₊₁² = xₙ² + 2 + xₙ⁻² ≥ xₙ² + 2`, so `xₙ² ≥ 2n`.

Source: https://math.stackexchange.com/questions/2355413
-/

namespace OMA.S_mse_2355413

theorem main : ∀ x : ℕ → ℝ, 0 < x 0 → (∀ n, x (n + 1) = x n + 1 / x n) → Filter.Tendsto x Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mse_2355413
