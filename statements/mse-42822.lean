import Mathlib

/-!
# A common root of ax³ + 3bx² + 3cx + d and ax² + 2bx + c gives (ac − b²)(bd − c²) ≥ 0

The question asks: if `ax³ + 3bx² + 3cx + d` and `ax² + 2bx + c` share a common root, prove that `(ac − b²)(bd − c²) ≥ 0`.
Formalized here for real coefficients and a common real root.

Source: https://math.stackexchange.com/questions/42822
-/

namespace OMA.S_mse_42822

theorem main : ∀ a b c d : ℝ, (∃ x : ℝ, a * x ^ 3 + 3 * b * x ^ 2 + 3 * c * x + d = 0 ∧ a * x ^ 2 + 2 * b * x + c = 0) → (a * c - b ^ 2) * (b * d - c ^ 2) ≥ 0 := by
  sorry

end OMA.S_mse_42822
