import Mathlib

/-!
# 2^n > 7n for every integer n >= 6

The question asks to show that `2^n > 7n` for every integer `n ≥ 6`.
Formalized here for natural `n ≥ 6`.

Source: https://math.stackexchange.com/questions/2407714
-/

namespace OMA.S_mse_2407714

theorem main : ∀ n : ℕ, 6 ≤ n → 7 * n < 2 ^ n := by
  sorry

end OMA.S_mse_2407714
