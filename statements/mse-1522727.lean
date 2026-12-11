import Mathlib

/-!
# x^2 = y^5 + 7 has no integer solutions

The question asks to prove that the Diophantine equation `x² = y⁵ + 7` has no solution in integers.

Source: https://math.stackexchange.com/questions/1522727
-/

namespace OMA.S_mse_1522727

theorem main : ¬ ∃ x y : ℤ, x ^ 2 = y ^ 5 + 7 := by
  sorry

end OMA.S_mse_1522727
