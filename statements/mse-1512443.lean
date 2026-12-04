import Mathlib

/-!
# 7 divides 4^n + 10 · 9^(2n-2)

The question asks to show that `4^n + 10 × 9^(2n-2)` is divisible by 7 for `n ∈ ℕ`.
Formalized here for every natural `n ≥ 1`, so that `2n - 2` is the true exponent.

Source: https://math.stackexchange.com/questions/1512443
-/

namespace OMA.S_mse_1512443

theorem main : ∀ n : ℕ, 1 ≤ n → 7 ∣ 4 ^ n + 10 * 9 ^ (2 * n - 2) := by
  sorry

end OMA.S_mse_1512443
