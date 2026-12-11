import Mathlib

/-!
# cos x · cos(x − 60°) · cos(x + 60°) = (1/4) cos 3x

The question: prove that `cos x · cos(x − 60°) · cos(x + 60°) = ¼ cos 3x`. Stated in radians (`60° = π/3`). Expanding, the product is `cos x (cos²x/4 − 3 sin²x/4) = cos³x − ¾ cos x = ¼(4cos³x − 3cos x) = ¼ cos 3x`.

Source: https://math.stackexchange.com/questions/1145406
-/

namespace OMA.S_mse_1145406

theorem main : ∀ x : ℝ, Real.cos x * Real.cos (x - Real.pi / 3) * Real.cos (x + Real.pi / 3) = Real.cos (3 * x) / 4 := by
  sorry

end OMA.S_mse_1145406
