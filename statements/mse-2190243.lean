import Mathlib

/-!
# x^2 - 3y = 5 has no integer solution

The question asks to show that the equation `x^2 - 3y = 5` has no solution in integers `x, y`.

Source: https://math.stackexchange.com/questions/2190243
-/

namespace OMA.S_mse_2190243

theorem main : ¬ ∃ x y : ℤ, x ^ 2 - 3 * y = 5 := by
  sorry

end OMA.S_mse_2190243
