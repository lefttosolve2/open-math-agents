import Mathlib

/-!
# If x = -1 solves x^3 - 2bx^2 - a^2 x + b^2 = 0 then 1 - sqrt 2 <= b <= 1 + sqrt 2

The question asks to show that if `x = -1` is a solution of `x^3 - 2bx^2 - a^2 x + b^2 = 0`, then `1 - √2 ≤ b ≤ 1 + √2`.
Formalized here for real `a, b`.

Source: https://math.stackexchange.com/questions/4872625
-/

namespace OMA.S_mse_4872625

theorem main : ∀ a b : ℝ, (-1) ^ 3 - 2 * b * (-1) ^ 2 - a ^ 2 * (-1) + b ^ 2 = 0 → 1 - √2 ≤ b ∧ b ≤ 1 + √2 := by
  sorry

end OMA.S_mse_4872625
