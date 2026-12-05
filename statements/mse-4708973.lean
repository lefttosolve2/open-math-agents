import Mathlib

/-!
# n^2 + n >= 42 when n >= 6 or n <= -7

The question asks to prove `n^2 + n ≥ 42` for integers `n ≥ 6` and for integers `n ≤ -7`.
Formalized here for every integer `n` with `n ≥ 6` or `n ≤ -7`.

Source: https://math.stackexchange.com/questions/4708973
-/

namespace OMA.S_mse_4708973

theorem main : ∀ n : ℤ, 6 ≤ n ∨ n ≤ -7 → 42 ≤ n ^ 2 + n := by
  sorry

end OMA.S_mse_4708973
