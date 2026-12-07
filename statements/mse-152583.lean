import Mathlib

/-!
# sin x + sin x · cot² x = csc x

The question: prove `sin x + sin x · cot² x = csc x`. Both sides need `sin x ≠ 0`, which is assumed; `csc x` is written `1 / sin x`. `sin x + sin x · cos²x/sin²x = (sin²x + cos²x)/sin x = 1/sin x`.

Source: https://math.stackexchange.com/questions/152583
-/

namespace OMA.S_mse_152583

theorem main : ∀ x : ℝ, Real.sin x ≠ 0 → Real.sin x + Real.sin x * Real.cot x ^ 2 = 1 / Real.sin x := by
  sorry

end OMA.S_mse_152583
