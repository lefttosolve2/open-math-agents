import Mathlib

/-!
# ax² + 2hxy + by² is positive definite iff a > 0 and h² < ab

The question asks to show that the condition for `P(x, y) = ax² + 2hxy + by²` to be positive definite is that `h² < ab`.
Formalized here as: `P(x, y) > 0` for every real `(x, y) ≠ (0, 0)` if and only if `a > 0` and `h² < ab`; the sign condition `a > 0` is part of the standard criterion and is needed (for `a < 0`, `b < 0`, `h = 0` one has `h² < ab` but `P` is negative definite).

Source: https://math.stackexchange.com/questions/905293
-/

namespace OMA.S_mse_905293

theorem main : ∀ a b h : ℝ, (∀ x y : ℝ, (x, y) ≠ (0, 0) → 0 < a * x ^ 2 + 2 * h * x * y + b * y ^ 2) ↔ (0 < a ∧ h ^ 2 < a * b) := by
  sorry

end OMA.S_mse_905293
