import Mathlib

/-!
# x^3 + 118x^2 + 24x = 1003 has no integer solutions

The question asks to prove that `x^3 + 118x^2 + 24x = 1003` has no integer solutions. Modulo `3` the left side is `0` or `2` while `1003 ≡ 1`.

Source: https://math.stackexchange.com/questions/2074729
-/

namespace OMA.S_mse_2074729

theorem main : ¬ ∃ x : ℤ, x ^ 3 + 118 * x ^ 2 + 24 * x = 1003 := by
  sorry

end OMA.S_mse_2074729
