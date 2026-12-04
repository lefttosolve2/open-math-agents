import Mathlib

/-!
# 2^n >= 2n - 1 for n >= 2

The question asks to prove by induction that `2^n ≥ 2n - 1` for natural `n ≥ 2`.

Source: https://math.stackexchange.com/questions/1020504
-/

namespace OMA.S_mse_1020504

theorem main : ∀ n : ℕ, 2 ≤ n → 2 * n - 1 ≤ 2 ^ n := by
  sorry

end OMA.S_mse_1020504
