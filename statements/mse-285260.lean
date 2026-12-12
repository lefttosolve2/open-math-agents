import Mathlib

/-!
# For the real roots x₁ > x₂ of 25x² − 5√76·x + 15 = 0, x₁⁶ + x₂⁶ = 66286/15625

The question: for the two real roots `x₁ > x₂` of `25x² − 5√76·x + 15 = 0`, find `x₁⁶ + x₂⁶` without solving the equation. Stated for real `x₁ > x₂` both satisfying the equation: `x₁⁶ + x₂⁶ = 66286/15625`. Subtracting the two equations gives `x₁ + x₂ = √76/5`, then `x₁x₂ = 3/5`, and `x₁⁶ + x₂⁶ = p³ − 3(x₁x₂)²p` with `p = x₁² + x₂² = 46/25`.

Source: https://math.stackexchange.com/questions/285260
-/

namespace OMA.S_mse_285260

theorem main : ∀ x₁ x₂ : ℝ, x₂ < x₁ → 25 * x₁ ^ 2 - 5 * Real.sqrt 76 * x₁ + 15 = 0 → 25 * x₂ ^ 2 - 5 * Real.sqrt 76 * x₂ + 15 = 0 → x₁ ^ 6 + x₂ ^ 6 = 66286 / 15625 := by
  sorry

end OMA.S_mse_285260
