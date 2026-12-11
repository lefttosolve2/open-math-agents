import Mathlib

/-!
# x^2 + xy - y^2 = 3 has no integer solutions

The question asks to show that the equation `x^2 + xy - y^2 = 3` does not have integer solutions.

Source: https://math.stackexchange.com/questions/498236
-/

namespace OMA.S_mse_498236

theorem main : ¬ ∃ x y : ℤ, x ^ 2 + x * y - y ^ 2 = 3 := by
  sorry

end OMA.S_mse_498236
