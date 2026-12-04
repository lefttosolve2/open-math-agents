import Mathlib

/-!
# 3^n > 2n^3 for n ≥ 6

The question asks to prove by induction that for all integers `n ≥ 6`, `3^n > 2n^3`.

Source: https://math.stackexchange.com/questions/3604289
-/

namespace OMA.S_mse_3604289

theorem main : ∀ n : ℕ, 6 ≤ n → 3 ^ n > 2 * n ^ 3 := by
  sorry

end OMA.S_mse_3604289
