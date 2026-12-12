import Mathlib

/-!
# x^13 + 12x + 13y^6 = 1 has no integer solutions

The question asks to show that the equation `x^13 + 12x + 13y^6 = 1` has no solution in integers `x, y`.

Source: https://math.stackexchange.com/questions/353596
-/

namespace OMA.S_mse_353596

theorem main : ∀ x y : ℤ, x ^ 13 + 12 * x + 13 * y ^ 6 ≠ 1 := by
  sorry

end OMA.S_mse_353596
