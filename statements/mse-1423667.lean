import Mathlib

/-!
# 5 divides 8^n - 3^n for n >= 1

The question asks to prove that for all `n ≥ 1`, `8^n - 3^n` is divisible by 5.
Formalized here for natural `n ≥ 1` (natural subtraction is exact here since `3^n ≤ 8^n`).

Source: https://math.stackexchange.com/questions/1423667
-/

namespace OMA.S_mse_1423667

theorem main : ∀ n : ℕ, 1 ≤ n → 5 ∣ 8 ^ n - 3 ^ n := by
  sorry

end OMA.S_mse_1423667
