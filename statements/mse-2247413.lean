import Mathlib

/-!
# 7 divides 3^(2n+1) + 2^(n-1) for n ≥ 1

The question asks to prove that `7 ∣ 3^(2n+1) + 2^(n-1)` for all `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2247413
-/

namespace OMA.S_mse_2247413

theorem main : ∀ n : ℕ, 1 ≤ n → 7 ∣ 3 ^ (2 * n + 1) + 2 ^ (n - 1) := by
  sorry

end OMA.S_mse_2247413
