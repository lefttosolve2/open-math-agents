import Mathlib

/-!
# 1897 divides 2903^n - 803^n - 464^n + 261^n

The question asks to prove that `A_n = 2903^n - 803^n - 464^n + 261^n` is divisible by `1897` for `n ∈ ℕ`. Here `1897 = 7·271`; pairing the terms one way gives `7`, the other way `271`.

Source: https://math.stackexchange.com/questions/1898389
-/

namespace OMA.S_mse_1898389

theorem main : ∀ n : ℕ, (1897 : ℤ) ∣ 2903 ^ n - 803 ^ n - 464 ^ n + 261 ^ n := by
  sorry

end OMA.S_mse_1898389
