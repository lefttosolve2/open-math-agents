import Mathlib

/-!
# 3^n ≥ n³ for all integers n ≥ 4

The question asks to prove by induction that `3^n ≥ n³` for all integers `n ≥ 4`.

Source: https://math.stackexchange.com/questions/2453882
-/

namespace OMA.S_mse_2453882

theorem main : ∀ n : ℕ, 4 ≤ n → n ^ 3 ≤ 3 ^ n := by
  sorry

end OMA.S_mse_2453882
