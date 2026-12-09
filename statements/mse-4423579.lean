import Mathlib

/-!
# √(1 + x²) ≤ √(1 + y²) + |x − y|

The question asks to show that for any `x, y ∈ ℝ`, `√(1 + x²) ≤ √(1 + y²) + |x − y|`.

Source: https://math.stackexchange.com/questions/4423579
-/

namespace OMA.S_mse_4423579

theorem main : ∀ x y : ℝ, Real.sqrt (1 + x ^ 2) ≤ Real.sqrt (1 + y ^ 2) + |x - y| := by
  sorry

end OMA.S_mse_4423579
