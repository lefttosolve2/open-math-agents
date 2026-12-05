import Mathlib

/-!
# 17 divides 3·5^(2n+1) + 2^(3n+1)

The question asks to prove that `3·5^(2n+1) + 2^(3n+1)` is divisible by `17` for all `n ∈ ℕ`.

Source: https://math.stackexchange.com/questions/2956214
-/

namespace OMA.S_mse_2956214

theorem main : ∀ n : ℕ, 17 ∣ 3 * 5 ^ (2 * n + 1) + 2 ^ (3 * n + 1) := by
  sorry

end OMA.S_mse_2956214
