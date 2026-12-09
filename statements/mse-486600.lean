import Mathlib

/-!
# The roots of x³ − bx² + a²x − a²b are b, ai and −ai

The question: given that `ai` is a root of `x³ − bx² + a²x − a²b = 0`, prove it and find the other roots. Formalized for real `a, b` and complex `x`: the roots are exactly `b`, `ai` and `−ai`, since the polynomial factors as `(x − b)(x − ai)(x + ai) = (x − b)(x² + a²)`.

Source: https://math.stackexchange.com/questions/486600
-/

namespace OMA.S_mse_486600

theorem main : ∀ (a b : ℝ) (x : ℂ), x ^ 3 - b * x ^ 2 + a ^ 2 * x - a ^ 2 * b = 0 ↔ x = b ∨ x = a * Complex.I ∨ x = -(a * Complex.I) := by
  sorry

end OMA.S_mse_486600
