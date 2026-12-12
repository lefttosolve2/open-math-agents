import Mathlib

/-!
# x^2 + y^2 + 1 > x sqrt(y^2 + 1) + y sqrt(x^2 + 1)

The question asks to prove `x^2 + y^2 + 1 > x√(y^2+1) + y√(x^2+1)`.
Formalized here for all real `x, y`.

Source: https://math.stackexchange.com/questions/2093930
-/

namespace OMA.S_mse_2093930

theorem main : ∀ x y : ℝ, x * Real.sqrt (y ^ 2 + 1) + y * Real.sqrt (x ^ 2 + 1) < x ^ 2 + y ^ 2 + 1 := by
  sorry

end OMA.S_mse_2093930
