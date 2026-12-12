import Mathlib

/-!
# If 0 < a < b and x + y = n then aⁿ < aˣbʸ < bⁿ

The question asks: when `0 < a < b` and `x + y = n`, prove `aⁿ < aˣ bʸ < bⁿ` for all positive integers `n`.
Formalized here for real `a`, `b` and positive integers `x`, `y` (with `x = 0` or `y = 0` one of the strict inequalities becomes an equality, so the exponents are taken positive).

Source: https://math.stackexchange.com/questions/2049561
-/

namespace OMA.S_mse_2049561

theorem main : ∀ a b : ℝ, 0 < a → a < b → ∀ x y n : ℕ, 0 < x → 0 < y → x + y = n → a ^ n < a ^ x * b ^ y ∧ a ^ x * b ^ y < b ^ n := by
  sorry

end OMA.S_mse_2049561
