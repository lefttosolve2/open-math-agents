import Mathlib

/-!
# x^2 + 5x - 1 is odd for every integer x

If `x` is an integer then `x^2 + 5x - 1` is odd.

Source: https://math.stackexchange.com/questions/1258288
-/

namespace OMA.S_mse_1258288

theorem main : ∀ x : ℤ, Odd (x ^ 2 + 5 * x - 1) := by
  sorry

end OMA.S_mse_1258288
