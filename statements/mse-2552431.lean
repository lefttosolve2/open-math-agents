import Mathlib

/-!
# ax^2 + bx + c = 0 has real roots if a(a + 7b + 49c) + c(a - b + c) < 0

The question asks to prove that the roots of `ax^2 + bx + c = 0` (`a ≠ 0`, real coefficients) are real if `a(a + 7b + 49c) + c(a - b + c) < 0`.
Formalized here as: under that condition the equation has a real solution.

Source: https://math.stackexchange.com/questions/2552431
-/

namespace OMA.S_mse_2552431

theorem main : ∀ a b c : ℝ, a ≠ 0 → a * (a + 7 * b + 49 * c) + c * (a - b + c) < 0 → ∃ x : ℝ, a * x ^ 2 + b * x + c = 0 := by
  sorry

end OMA.S_mse_2552431
