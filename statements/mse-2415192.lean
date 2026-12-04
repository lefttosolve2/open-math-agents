import Mathlib

/-!
# 19 divides 5^(2n+1) 2^(n+2) + 3^(n+2) 2^(2n+1)

The question asks to prove that `5^(2n+1) · 2^(n+2) + 3^(n+2) · 2^(2n+1)` is divisible by `19` for all whole numbers `n ≥ 0`.

Source: https://math.stackexchange.com/questions/2415192
-/

namespace OMA.S_mse_2415192

theorem main : ∀ n : ℕ, 19 ∣ 5 ^ (2 * n + 1) * 2 ^ (n + 2) + 3 ^ (n + 2) * 2 ^ (2 * n + 1) := by
  sorry

end OMA.S_mse_2415192
