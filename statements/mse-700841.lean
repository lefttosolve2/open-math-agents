import Mathlib

/-!
# (a+b)^n <= 2^(n-1) (a^n + b^n)

The question asks to prove `(a+b)^n ≤ 2^{n-1}(a^n + b^n)` for every positive integer `n`.
Formalized here for real `a, b ≥ 0` (the inequality fails for some negative values, e.g. `a = -2, b = 1, n = 3`) and natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/700841
-/

namespace OMA.S_mse_700841

theorem main : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ n : ℕ, 1 ≤ n → (a + b) ^ n ≤ 2 ^ (n - 1) * (a ^ n + b ^ n) := by
  sorry

end OMA.S_mse_700841
