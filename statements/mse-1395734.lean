import Mathlib

/-!
# 6x^2 + 12x + 8 is never a perfect cube

The question asks for techniques to show that `6x^2 + 12x + 8` is not a perfect cube for integers `x > 0`.
Formalized here: for positive integers `x` and any integer `y`, `6x^2 + 12x + 8 ≠ y^3`.
The proof uses `6x^2 + 12x + 8 = (x+2)^3 - x^3` and Fermat's Last Theorem for exponent `3`.

Source: https://math.stackexchange.com/questions/1395734
-/

namespace OMA.S_mse_1395734

theorem main : ∀ x y : ℤ, 0 < x → 6 * x ^ 2 + 12 * x + 8 ≠ y ^ 3 := by
  sorry

end OMA.S_mse_1395734
