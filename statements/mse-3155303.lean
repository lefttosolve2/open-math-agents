import Mathlib

/-!
# 24 divides 2·7^n + 3·5^n - 5

The question asks to prove that `2 × 7^n + 3 × 5^n - 5` is divisible by `24` for every natural number `n`.

Source: https://math.stackexchange.com/questions/3155303
-/

namespace OMA.S_mse_3155303

theorem main : ∀ n : ℕ, 24 ∣ 2 * 7 ^ n + 3 * 5 ^ n - 5 := by
  sorry

end OMA.S_mse_3155303
