import Mathlib

/-!
# (b^2 + 3a^2)^2 - 4ab(2b^2 - ab - 6a^2) is a perfect square

The question asks to show that `(b^2 + 3a^2)^2 - 4ab(2b^2 - ab - 6a^2)` is a perfect square.
Formalized here: for all integers `a, b` it is the square of an integer.

Source: https://math.stackexchange.com/questions/872331
-/

namespace OMA.S_mse_872331

theorem main : ∀ a b : ℤ, ∃ t : ℤ, (b ^ 2 + 3 * a ^ 2) ^ 2 - 4 * a * b * (2 * b ^ 2 - a * b - 6 * a ^ 2) = t ^ 2 := by
  sorry

end OMA.S_mse_872331
