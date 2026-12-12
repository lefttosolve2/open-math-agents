import Mathlib

/-!
# Minimum value of cos x + cos y + cos(x - y)

The question asks for the minimum value of `cos x + cos y + cos(x - y)` over real `x, y` (numerically `-3/2`).
Formalized here: `-3/2` is the least element of the set of values of the expression.

Source: https://math.stackexchange.com/questions/1419019
-/

namespace OMA.S_mse_1419019

theorem main : IsLeast {z : ℝ | ∃ x y : ℝ, z = Real.cos x + Real.cos y + Real.cos (x - y)} (-3 / 2) := by
  sorry

end OMA.S_mse_1419019
