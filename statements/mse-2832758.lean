import Mathlib

/-!
# 1 + x + y is not xy for positive odd x, y

The question asks to prove that `1 + x + y ≠ xy` when `x` and `y` are positive odd numbers.
Formalized here for integers `x, y > 0` that are `Odd`.

Source: https://math.stackexchange.com/questions/2832758
-/

namespace OMA.S_mse_2832758

theorem main : ∀ x y : ℤ, 0 < x → 0 < y → Odd x → Odd y → 1 + x + y ≠ x * y := by
  sorry

end OMA.S_mse_2832758
