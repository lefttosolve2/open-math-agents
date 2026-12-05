import Mathlib

/-!
# If x^2 - 5xy - 3 is even then x + y is odd

The question asks to prove that if `x^2 - 5xy - 3` is even, then `x + y` is odd, where `x, y ∈ ℤ`.

Source: https://math.stackexchange.com/questions/171108
-/

namespace OMA.S_mse_171108

theorem main : ∀ x y : ℤ, Even (x ^ 2 - 5 * x * y - 3) → Odd (x + y) := by
  sorry

end OMA.S_mse_171108
