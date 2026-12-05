import Mathlib

/-!
# 7 divides 1 + 2^(2^n) + 2^(2^(n+1))

The question asks to prove that for all `n ∈ ℕ`, `7 ∣ 1 + 2^(2^n) + 2^(2^(n+1))`.

Source: https://math.stackexchange.com/questions/1896502
-/

namespace OMA.S_mse_1896502

theorem main : ∀ n : ℕ, 7 ∣ 1 + 2 ^ 2 ^ n + 2 ^ 2 ^ (n + 1) := by
  sorry

end OMA.S_mse_1896502
