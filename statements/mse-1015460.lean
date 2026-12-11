import Mathlib

/-!
# 7 divides 2^n + 2^(n-1) + 2^(n-2) + 8^n - 8^(n-2)

The question asks to prove that `2^n + 2^(n-1) + 2^(n-2) + 8^n - 8^(n-2)` is a multiple of `7` for every natural `n ≥ 2`.

Source: https://math.stackexchange.com/questions/1015460
-/

namespace OMA.S_mse_1015460

theorem main : ∀ n : ℕ, 2 ≤ n → 7 ∣ 2 ^ n + 2 ^ (n - 1) + 2 ^ (n - 2) + 8 ^ n - 8 ^ (n - 2) := by
  sorry

end OMA.S_mse_1015460
