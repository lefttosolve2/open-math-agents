import Mathlib

/-!
# 3 divides 2^n + (-1)^(n+1)

The question asks to prove that `2^n + (-1)^(n+1)` is divisible by `3` for `n ∈ ℕ`.

Source: https://math.stackexchange.com/questions/1450472
-/

namespace OMA.S_mse_1450472

theorem main : ∀ n : ℕ, (3 : ℤ) ∣ 2 ^ n + (-1) ^ (n + 1) := by
  sorry

end OMA.S_mse_1450472
