import Mathlib

/-!
# cot²(2x) + cos²(2x) + sin²(2x) = csc²(2x)

The question asks for a proof of `cot²(2x) + cos²(2x) + sin²(2x) = csc²(2x)`.
Formalized here: for every real `x` with `sin (2x) ≠ 0`, `(cos (2x) / sin (2x))^2 + cos (2x)^2 + sin (2x)^2 = (1 / sin (2x))^2`.

Source: https://math.stackexchange.com/questions/242403
-/

namespace OMA.S_mse_242403

theorem main : ∀ x : ℝ, Real.sin (2 * x) ≠ 0 → (Real.cos (2 * x) / Real.sin (2 * x)) ^ 2 + Real.cos (2 * x) ^ 2 + Real.sin (2 * x) ^ 2 = (1 / Real.sin (2 * x)) ^ 2 := by
  sorry

end OMA.S_mse_242403
