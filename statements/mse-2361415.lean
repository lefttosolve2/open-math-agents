import Mathlib

/-!
# 2x/(x² + 1) lies between −1 and 1

The question asks to prove, by an algebraic method, that `y = 2x/(x² + 1)` lies between `−1` and `1` inclusive, and hence to find its minimum and maximum.
Formalized here for real `x`: the bounds hold for every `x`, and they are attained at `x = −1` and `x = 1`.

Source: https://math.stackexchange.com/questions/2361415
-/

namespace OMA.S_mse_2361415

theorem main : (∀ x : ℝ, -1 ≤ 2 * x / (x ^ 2 + 1) ∧ 2 * x / (x ^ 2 + 1) ≤ 1) ∧ 2 * (-1 : ℝ) / ((-1) ^ 2 + 1) = -1 ∧ 2 * (1 : ℝ) / (1 ^ 2 + 1) = 1 := by
  sorry

end OMA.S_mse_2361415
