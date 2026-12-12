import Mathlib

/-!
# (cos 2x + cos 2y)/(sin x + cos y) = 2 cos y − 2 sin x

The question: prove `(cos 2x + cos 2y)/(sin x + cos y) = 2 cos y − 2 sin x`. The left side needs `sin x + cos y ≠ 0`, which is assumed. `cos 2x + cos 2y = 2cos²y − 2sin²x = 2(cos y − sin x)(cos y + sin x)`.

Source: https://math.stackexchange.com/questions/1212213
-/

namespace OMA.S_mse_1212213

theorem main : ∀ x y : ℝ, Real.sin x + Real.cos y ≠ 0 → (Real.cos (2 * x) + Real.cos (2 * y)) / (Real.sin x + Real.cos y) = 2 * Real.cos y - 2 * Real.sin x := by
  sorry

end OMA.S_mse_1212213
