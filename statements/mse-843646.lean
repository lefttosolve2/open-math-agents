import Mathlib

/-!
# 1897 divides 2903^n - 803^n - 464^n + 261^n

The question asks to show that `2903^n - 803^n - 464^n + 261^n` is divisible by `1897` for all integers `n ≥ 1`. The expression is taken in `ℤ`; `1897 = 7 · 271`.

Source: https://math.stackexchange.com/questions/843646
-/

namespace OMA.S_mse_843646

theorem main : ∀ n : ℕ, 1 ≤ n → (1897 : ℤ) ∣ 2903 ^ n - 803 ^ n - 464 ^ n + 261 ^ n := by
  sorry

end OMA.S_mse_843646
