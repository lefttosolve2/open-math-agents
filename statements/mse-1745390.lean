import Mathlib

/-!
# 40 divides 3^(4N) - 1

The question asks to prove that `40 ∣ 3^(4N) - 1` for all integers `N`; the exponent is taken as a natural number `N ≥ 0`.

Source: https://math.stackexchange.com/questions/1745390
-/

namespace OMA.S_mse_1745390

theorem main : ∀ N : ℕ, 40 ∣ 3 ^ (4 * N) - 1 := by
  sorry

end OMA.S_mse_1745390
