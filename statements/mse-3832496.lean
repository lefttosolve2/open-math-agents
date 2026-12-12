import Mathlib

/-!
# 10 divides 7 · 11^(2n+1) - 3^(4n-1) for n ≥ 1

The question asks to prove that `7 · 11^(2n+1) - 3^(4n-1)` is divisible by `10`; the exponent `4n - 1` requires `n ≥ 1`.

Source: https://math.stackexchange.com/questions/3832496
-/

namespace OMA.S_mse_3832496

theorem main : ∀ n : ℕ, 1 ≤ n → (10 : ℤ) ∣ 7 * 11 ^ (2 * n + 1) - 3 ^ (4 * n - 1) := by
  sorry

end OMA.S_mse_3832496
