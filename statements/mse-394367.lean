import Mathlib

/-!
# If y^3 = x^2 + 2 in integers then y is odd

The question asks to show that `y` is odd in any integer solution of `y^3 = x^2 + 2`.
Formalized here for integers `x` and `y`.

Source: https://math.stackexchange.com/questions/394367
-/

namespace OMA.S_mse_394367

theorem main : ∀ x y : ℤ, y ^ 3 = x ^ 2 + 2 → Odd y := by
  sorry

end OMA.S_mse_394367
