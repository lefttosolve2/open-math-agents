import Mathlib

/-!
# One of (a+b+c)² - 9bc, (a+b+c)² - 9ca, (a+b+c)² - 9ab is non-negative

The question: for real `a, b, c`, prove at least one of `(a+b+c)² - 9bc`, `(a+b+c)² - 9ca`, `(a+b+c)² - 9ab` is non-negative.

Source: https://math.stackexchange.com/questions/900315
-/

namespace OMA.S_mse_900315

theorem main : ∀ a b c : ℝ, 0 ≤ (a + b + c) ^ 2 - 9 * (b * c) ∨ 0 ≤ (a + b + c) ^ 2 - 9 * (c * a) ∨ 0 ≤ (a + b + c) ^ 2 - 9 * (a * b) := by
  sorry

end OMA.S_mse_900315
