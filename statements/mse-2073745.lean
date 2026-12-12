import Mathlib

/-!
# 10^(n+1) + 3·10^n + 5 is divisible by 9

For every natural number `n`, `10^(n+1) + 3 · 10^n + 5` is divisible by `9`.

Source: https://math.stackexchange.com/questions/2073745
-/

namespace OMA.S_mse_2073745

theorem main : ∀ n : ℕ, 9 ∣ 10 ^ (n + 1) + 3 * 10 ^ n + 5 := by
  sorry

end OMA.S_mse_2073745
