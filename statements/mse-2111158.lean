import Mathlib

/-!
# x - 1 = 0 has a solution in the naturals and x + 1 = 0 does not

`x - 1 = 0` has a solution among the natural numbers and `x + 1 = 0` does not. The equations are
read in the integers, so truncated subtraction plays no role.

Source: https://math.stackexchange.com/questions/2111158
-/

namespace OMA.S_mse_2111158

theorem main : (∃ x : ℕ, (x : ℤ) - 1 = 0) ∧ ¬ ∃ x : ℕ, (x : ℤ) + 1 = 0 := by
  sorry

end OMA.S_mse_2111158
