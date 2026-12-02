import Mathlib

/-!
# alpha(beta+1) ≤ (5/3) alpha^2 + (1/3) beta^2 for nonnegative integers

The question asks how to show `α(β+1) ≤ (5/3)α² + (1/3)β²` for nonnegative integers `α` and `β`.
Formalized here: for integers `a b ≥ 0`, `3 * (a * (b + 1)) ≤ 5 * a ^ 2 + b ^ 2` (the inequality multiplied by `3`).

Source: https://math.stackexchange.com/questions/3909210
-/

namespace OMA.S_mse_3909210

theorem main : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → 3 * (a * (b + 1)) ≤ 5 * a ^ 2 + b ^ 2 := by
  sorry

end OMA.S_mse_3909210
