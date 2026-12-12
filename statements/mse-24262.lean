import Mathlib

/-!
# 3^(4n+2) + 1 is divisible by 10

The question asks to show that for every `n ∈ ℕ`, `3^{4n+2} + 1` is divisible by `10`.

Source: https://math.stackexchange.com/questions/24262
-/

namespace OMA.S_mse_24262

theorem main : ∀ n : ℕ, 10 ∣ 3 ^ (4 * n + 2) + 1 := by
  sorry

end OMA.S_mse_24262
