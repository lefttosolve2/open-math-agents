import Mathlib

/-!
# 7 divides 3^(2n+1) + 2^(n+2)

The question asks to prove that `3^{2n+1} + 2^{n+2}` is divisible by `7` for all `n ≥ 0`.

Source: https://math.stackexchange.com/questions/233937
-/

namespace OMA.S_mse_233937

theorem main : ∀ n : ℕ, 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n + 2) := by
  sorry

end OMA.S_mse_233937
