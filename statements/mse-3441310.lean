import Mathlib

/-!
# 30 divides 5^(2n+1) - 3^(2n+1) - 2^(2n+1)

The question asks to prove that `5^(2n+1) - 3^(2n+1) - 2^(2n+1)` is divisible by `30` for all integers `n ≥ 0`.

Source: https://math.stackexchange.com/questions/3441310
-/

namespace OMA.S_mse_3441310

theorem main : ∀ n : ℕ, (30 : ℤ) ∣ 5 ^ (2 * n + 1) - 3 ^ (2 * n + 1) - 2 ^ (2 * n + 1) := by
  sorry

end OMA.S_mse_3441310
