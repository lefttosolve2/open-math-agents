import Mathlib

/-!
# √k + 1/(√k + √(k + 1)) = √(k + 1)

The question: prove that `√k + 1/(√k + √(k + 1)) = √(k + 1)`. Stated for real `k ≥ 0`. Rationalizing, `1/(√k + √(k + 1)) = √(k + 1) − √k` because `(√(k + 1) − √k)(√(k + 1) + √k) = (k + 1) − k = 1`.

Source: https://math.stackexchange.com/questions/1146305
-/

namespace OMA.S_mse_1146305

theorem main : ∀ k : ℝ, 0 ≤ k → Real.sqrt k + 1 / (Real.sqrt k + Real.sqrt (k + 1)) = Real.sqrt (k + 1) := by
  sorry

end OMA.S_mse_1146305
