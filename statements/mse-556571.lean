import Mathlib

/-!
# Real zeros of 2x^3 + 10x^2 + 5x - 12

The question asks for all real zeros of `f(x) = 2x^3 + 10x^2 + 5x - 12`.
Formalized here as the solution set over `ℝ`: `{-4, (-1 + √7)/2, (-1 - √7)/2}`.

Source: https://math.stackexchange.com/questions/556571
-/

namespace OMA.S_mse_556571

theorem main : {x : ℝ | 2 * x ^ 3 + 10 * x ^ 2 + 5 * x - 12 = 0} = {-4, (-1 + Real.sqrt 7) / 2, (-1 - Real.sqrt 7) / 2} := by
  sorry

end OMA.S_mse_556571
