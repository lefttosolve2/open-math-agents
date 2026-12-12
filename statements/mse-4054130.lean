import Mathlib

/-!
# x² + y² + 1 ≥ xy + x + y for all real x, y

The question asks to prove that for all `x, y ∈ ℝ` the inequality `x² + y² + 1 ≥ xy + x + y` holds.

Source: https://math.stackexchange.com/questions/4054130
-/

namespace OMA.S_mse_4054130

theorem main : ∀ x y : ℝ, x ^ 2 + y ^ 2 + 1 ≥ x * y + x + y := by
  sorry

end OMA.S_mse_4054130
