import Mathlib

/-!
# The square root of a Mersenne number 2^n - 1 is irrational

The question asks to prove that the square root of a Mersenne number `k = 2^n - 1` is irrational. The statement assumes `n ≥ 2` (for `n = 1`, `k = 1` and for `n = 0`, `k = 0`, whose square roots are rational). For `n ≥ 2`, `2^n - 1 ≡ 3 (mod 4)` is not a perfect square.

Source: https://math.stackexchange.com/questions/748945
-/

namespace OMA.S_mse_748945

theorem main : ∀ n : ℕ, 2 ≤ n → Irrational (Real.sqrt ((2 : ℝ) ^ n - 1)) := by
  sorry

end OMA.S_mse_748945
