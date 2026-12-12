import Mathlib

/-!
# 9 divides 5·10^n + 10^(n-1) + 3

The question asks to show that `5·10^n + 10^(n-1) + 3` is divisible by `9`. Formalized for `n ≥ 1`; the digit sum is `5 + 1 + 3 = 9`.

Source: https://math.stackexchange.com/questions/2000123
-/

namespace OMA.S_mse_2000123

theorem main : ∀ n : ℕ, 1 ≤ n → 9 ∣ 5 * 10 ^ n + 10 ^ (n - 1) + 3 := by
  sorry

end OMA.S_mse_2000123
