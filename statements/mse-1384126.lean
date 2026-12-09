import Mathlib

/-!
# For positive integers a, b, the numbers a + b² and a² + b are not both squares

The question: show for positive integers `a, b` that `a + b²` and `a² + b` cannot both be squares. If `a ≥ b` then `a² < a² + b ≤ a² + a < (a + 1)²`; if `b ≥ a` the same holds for `b² + a` between `b²` and `(b + 1)²`.

Source: https://math.stackexchange.com/questions/1384126
-/

namespace OMA.S_mse_1384126

theorem main : ∀ a b : ℕ, 0 < a → 0 < b → ¬ ((∃ x : ℕ, a + b ^ 2 = x ^ 2) ∧ ∃ y : ℕ, a ^ 2 + b = y ^ 2) := by
  sorry

end OMA.S_mse_1384126
