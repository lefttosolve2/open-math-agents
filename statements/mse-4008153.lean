import Mathlib

/-!
# The real solutions of x² + y⁴ = 20, x⁴ + y² = 20 are x, y = ±2

The question: solve the system `x² + y⁴ = 20`, `x⁴ + y² = 20`. Stated over the reals: the solutions are exactly `x ∈ {2, −2}`, `y ∈ {2, −2}`. Subtracting gives `(x² − y²)(x² + y² − 1) = 0`. If `x² + y² = 1`, then `x² + y⁴ ≤ 2 < 20`. So `x² = y²`, and `x⁴ + x² − 20 = (x² − 4)(x² + 5) = 0` gives `x² = y² = 4`.

Source: https://math.stackexchange.com/questions/4008153
-/

namespace OMA.S_mse_4008153

theorem main : ∀ x y : ℝ, (x ^ 2 + y ^ 4 = 20 ∧ x ^ 4 + y ^ 2 = 20) ↔ ((x = 2 ∨ x = -2) ∧ (y = 2 ∨ y = -2)) := by
  sorry

end OMA.S_mse_4008153
