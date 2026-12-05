import Mathlib

/-!
# 3^(n+1) divides 2^(3^n) + 1 for all n

The question asks to describe all positive integers `n` such that `3^(n+1)` divides `2^(3^n) + 1`. The answer is every `n`; stated for all `n ∈ ℕ`.

Source: https://math.stackexchange.com/questions/1591176
-/

namespace OMA.S_mse_1591176

theorem main : ∀ n : ℕ, (3 : ℤ) ^ (n + 1) ∣ 2 ^ 3 ^ n + 1 := by
  sorry

end OMA.S_mse_1591176
