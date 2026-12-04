import Mathlib

/-!
# x^2 - 7y^2 = 67 has no integer solutions

The question asks to prove that the Diophantine equation `x² − 7y² = 67` has no solutions in integers.

Source: https://math.stackexchange.com/questions/2295377
-/

namespace OMA.S_mse_2295377

theorem main : ¬ ∃ x y : ℤ, x ^ 2 - 7 * y ^ 2 = 67 := by
  sorry

end OMA.S_mse_2295377
