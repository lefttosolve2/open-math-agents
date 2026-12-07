import Mathlib

/-!
# If α + β − γ = π, then sin²α + sin²β − sin²γ = 2 sin α sin β cos γ

The question: given `α + β − γ = π`, prove `sin²α + sin²β − sin²γ = 2 sin α sin β cos γ`. Stated for real `α, β, γ`. `γ = α + β − π`, so `sin γ = −sin(α + β)` and `cos γ = −cos(α + β)`; expanding and using `sin² + cos² = 1` gives the identity.

Source: https://math.stackexchange.com/questions/3523461
-/

namespace OMA.S_mse_3523461

theorem main : ∀ α β γ : ℝ, α + β - γ = Real.pi → Real.sin α ^ 2 + Real.sin β ^ 2 - Real.sin γ ^ 2 = 2 * Real.sin α * Real.sin β * Real.cos γ := by
  sorry

end OMA.S_mse_3523461
