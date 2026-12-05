import Mathlib

/-!
# 1/a^3 + 1/b^3 for the roots of x^2 - 2√(√2+1) x + √(√2+1) = 0

The question takes `a, b` the solutions of `x^2 - 2√(√2+1)·x + √(√2+1) = 0` and asks for `1/a^3 + 1/b^3`.
Formalized here for two distinct real roots `a ≠ b` (the discriminant is positive, so there are two): the value is `8 - 6/√(√2+1)`.

Source: https://math.stackexchange.com/questions/1769099
-/

namespace OMA.S_mse_1769099

theorem main : ∀ a b : ℝ, a ≠ b → a ^ 2 - 2 * Real.sqrt (Real.sqrt 2 + 1) * a + Real.sqrt (Real.sqrt 2 + 1) = 0 → b ^ 2 - 2 * Real.sqrt (Real.sqrt 2 + 1) * b + Real.sqrt (Real.sqrt 2 + 1) = 0 → 1 / a ^ 3 + 1 / b ^ 3 = 8 - 6 / Real.sqrt (Real.sqrt 2 + 1) := by
  sorry

end OMA.S_mse_1769099
