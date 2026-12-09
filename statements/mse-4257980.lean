import Mathlib

/-!
# √(n² + 1) is irrational for every positive integer n

The question: prove that `√(n² + 1)` is irrational. Here `n` is a positive integer (for `n = 0` the value is `1`). `n² < n² + 1 < (n + 1)²`, so `n² + 1` is not a perfect square.

Source: https://math.stackexchange.com/questions/4257980
-/

namespace OMA.S_mse_4257980

theorem main : ∀ n : ℕ, 1 ≤ n → Irrational (Real.sqrt ((n : ℝ) ^ 2 + 1)) := by
  sorry

end OMA.S_mse_4257980
