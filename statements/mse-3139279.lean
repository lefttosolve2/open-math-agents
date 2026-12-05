import Mathlib

/-!
# 7^n + 1 is divisible by 8 for odd n and leaves remainder 2 for even n

The question asks to prove that `7^n + 1` is divisible by `8` when `n` is odd, and to give the remainder of `7^n + 1` divided by `8` when `n` is even. The answer: the remainder is `2`.

Source: https://math.stackexchange.com/questions/3139279
-/

namespace OMA.S_mse_3139279

theorem main : ∀ n : ℕ, (n % 2 = 1 → 8 ∣ 7 ^ n + 1) ∧ (n % 2 = 0 → (7 ^ n + 1) % 8 = 2) := by
  sorry

end OMA.S_mse_3139279
