import Mathlib

/-!
# x² + 2(1+a)x + (3a² + 4ab + 4b² + 2) = 0 has a real root for exactly one pair (a, b); there a + b = 1/2

The question: there is a single pair `(a, b)` of reals such that `x² + 2(1 + a)x + (3a² + 4ab + 4b² + 2) = 0` has a real solution `x`. For this pair, what is `a + b`? Answer: the pair is `(1, −1/2)`, so `a + b = 1/2`.

Source: https://math.stackexchange.com/questions/2088239
-/

namespace OMA.S_mse_2088239

theorem main : (∃! p : ℝ × ℝ, ∃ x : ℝ, x ^ 2 + 2 * (1 + p.1) * x + (3 * p.1 ^ 2 + 4 * p.1 * p.2 + 4 * p.2 ^ 2 + 2) = 0) ∧ ∀ a b : ℝ, (∃ x : ℝ, x ^ 2 + 2 * (1 + a) * x + (3 * a ^ 2 + 4 * a * b + 4 * b ^ 2 + 2) = 0) → a + b = 1 / 2 := by
  sorry

end OMA.S_mse_2088239
