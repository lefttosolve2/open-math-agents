import Mathlib

/-!
# 44 divides 7^(2n+1) + 5^(n+3) for all n ≥ 0

The question asks to prove by induction that for all non-negative integers `n`, `7^(2n+1) + 5^(n+3)` is divisible by `44`.

Source: https://math.stackexchange.com/questions/3042363
-/

namespace OMA.S_mse_3042363

theorem main : ∀ n : ℕ, 44 ∣ 7 ^ (2 * n + 1) + 5 ^ (n + 3) := by
  sorry

end OMA.S_mse_3042363
