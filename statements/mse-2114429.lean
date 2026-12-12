import Mathlib

/-!
# x² + y² + z² = 999 has no integer solutions

The question asks to prove that `x² + y² + z² = 999` has no integer solutions.

Source: https://math.stackexchange.com/questions/2114429
-/

namespace OMA.S_mse_2114429

theorem main : ¬ ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 999 := by
  sorry

end OMA.S_mse_2114429
