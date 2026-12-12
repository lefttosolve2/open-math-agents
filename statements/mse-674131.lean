import Mathlib

/-!
# 3^(n+1) + 3^n + 3^(n-1) is divisible by 13

The question asks to prove that `3^{n+1} + 3^n + 3^{n-1}` is divisible by `13`.
Formalized here for natural `n ≥ 1`, so that `n - 1` is a natural number.

Source: https://math.stackexchange.com/questions/674131
-/

namespace OMA.S_mse_674131

theorem main : ∀ n : ℕ, 1 ≤ n → 13 ∣ 3 ^ (n + 1) + 3 ^ n + 3 ^ (n - 1) := by
  sorry

end OMA.S_mse_674131
