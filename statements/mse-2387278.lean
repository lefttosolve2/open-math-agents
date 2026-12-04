import Mathlib

/-!
# The roots of x^2 - 4abx + (a^2+2b^2)^2 = 0 are imaginary

The question asks to show that the roots of `x^2 - 4abx + (a^2+2b^2)^2 = 0` are imaginary.
Formalized here as: for real `a, b` not both zero, the equation has no real root (when `a = b = 0` it has the real root `0`).

Source: https://math.stackexchange.com/questions/2387278
-/

namespace OMA.S_mse_2387278

theorem main : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ∀ x : ℝ, x ^ 2 - 4 * a * b * x + (a ^ 2 + 2 * b ^ 2) ^ 2 ≠ 0 := by
  sorry

end OMA.S_mse_2387278
