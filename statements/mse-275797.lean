import Mathlib

/-!
# 15x^2 - 7y^2 = 9 has no integer solutions

The question asks to show that `15x^2 - 7y^2 = 9` has no integer solutions. Modulo `5` it reads `3y^2 ≡ 4`, i.e. `y^2 ≡ 3`, which has no solution.

Source: https://math.stackexchange.com/questions/275797
-/

namespace OMA.S_mse_275797

theorem main : ¬ ∃ x y : ℤ, 15 * x ^ 2 - 7 * y ^ 2 = 9 := by
  sorry

end OMA.S_mse_275797
