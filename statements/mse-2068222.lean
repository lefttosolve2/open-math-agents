import Mathlib

/-!
# x^2 + y^2 + z^2 = 2015 has no integer solutions

The question asks to prove that the equation `x^2 + y^2 + z^2 = 2015` has no integer solutions.

Source: https://math.stackexchange.com/questions/2068222
-/

namespace OMA.S_mse_2068222

theorem main : ¬ ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 2015 := by
  sorry

end OMA.S_mse_2068222
