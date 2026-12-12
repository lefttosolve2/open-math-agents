import Mathlib

/-!
# (5^{x-1} + 5^{x+1})^2 / (25^{x-1} + 25^{x+1}) = 338/313

The question asks to prove `(5^{x-1} + 5^{x+1})^2 / (25^{x-1} + 25^{x+1}) = 338/313`.
Formalized for every real `x`, with real powers of 5 and 25.

Source: https://math.stackexchange.com/questions/102260
-/

namespace OMA.S_mse_102260

theorem main : ∀ x : ℝ, ((5 : ℝ) ^ (x - 1) + (5 : ℝ) ^ (x + 1)) ^ 2 / ((25 : ℝ) ^ (x - 1) + (25 : ℝ) ^ (x + 1)) = 338 / 313 := by
  sorry

end OMA.S_mse_102260
