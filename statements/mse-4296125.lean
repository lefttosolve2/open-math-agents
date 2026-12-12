import Mathlib

/-!
# Values of a and b with (ax + 5)^2 = 16x^2 + bx + 25 for all x

The question asks for all `a, b` such that `(ax+5)^2 = 16x^2 + bx + 25` holds for all `x`.
Formalized here: for real `a, b`, the identity holds for all real `x` iff `(a, b) = (4, 40)` or `(a, b) = (-4, -40)`.

Source: https://math.stackexchange.com/questions/4296125
-/

namespace OMA.S_mse_4296125

theorem main : ∀ a b : ℝ, (∀ x : ℝ, (a * x + 5) ^ 2 = 16 * x ^ 2 + b * x + 25) ↔ ((a = 4 ∧ b = 40) ∨ (a = -4 ∧ b = -40)) := by
  sorry

end OMA.S_mse_4296125
