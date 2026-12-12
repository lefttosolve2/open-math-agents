import Mathlib

/-!
# 3 divides 2^n + 3^n - 5^n for n ≥ 1

The question asks to prove that `2^n + 3^n - 5^n` is divisible by `3` for all integers `n ≥ 1`. The expression is taken in `ℤ`.

Source: https://math.stackexchange.com/questions/78834
-/

namespace OMA.S_mse_78834

theorem main : ∀ n : ℕ, 1 ≤ n → (3 : ℤ) ∣ 2 ^ n + 3 ^ n - 5 ^ n := by
  sorry

end OMA.S_mse_78834
