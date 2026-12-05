import Mathlib

/-!
# 133 divides 11^(n+1) + 12^(2n-1)

The question asks to show that `11^(n+1) + 12^(2n-1)` is divisible by `133`. Formalized for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/150979
-/

namespace OMA.S_mse_150979

theorem main : ∀ n : ℕ, 1 ≤ n → 133 ∣ 11 ^ (n + 1) + 12 ^ (2 * n - 1) := by
  sorry

end OMA.S_mse_150979
