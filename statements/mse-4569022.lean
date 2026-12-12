import Mathlib

/-!
# 9^n + 1 divisible by 365

The question asks for all non-negative integers `n` such that `9^n + 1` is divisible by `365`.
Formalized here: for every natural number `n`, `365 ∣ 9 ^ n + 1` holds exactly when `n % 6 = 3`.

Source: https://math.stackexchange.com/questions/4569022
-/

namespace OMA.S_mse_4569022

theorem main : ∀ n : ℕ, 365 ∣ 9 ^ n + 1 ↔ n % 6 = 3 := by
  sorry

end OMA.S_mse_4569022
