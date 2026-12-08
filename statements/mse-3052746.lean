import Mathlib

/-!
# The only real solution of 2x = √(x + 3) is x = 1

The question: solving `2x = √(x + 3)` by squaring and completing the square gave `x = 3/2, −1/2`, which is wrong; what went wrong? Stated: for real `x`, `2x = √(x + 3)` exactly when `x = 1`. Squaring gives `4x² − x − 3 = (x − 1)(4x + 3) = 0`; the root `x = −3/4` is extraneous because `2x = √(x + 3) ≥ 0` forces `x ≥ 0`.

Source: https://math.stackexchange.com/questions/3052746
-/

namespace OMA.S_mse_3052746

theorem main : ∀ x : ℝ, 2 * x = Real.sqrt (x + 3) ↔ x = 1 := by
  sorry

end OMA.S_mse_3052746
