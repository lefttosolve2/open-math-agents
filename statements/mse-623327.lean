import Mathlib

/-!
# 1 + 1/2² + 1/3² + ⋯ + 1/n² < 5/3

The question: for every positive integer `n`, show `1 + 1/2² + ⋯ + 1/n² < 5/3` without using `ζ(2) = π²/6`. By induction the sum is at most `5/3 − 2/(2n + 1)`, since `1/(n + 1)² ≤ 2/(2n + 1) − 2/(2n + 3) = 4/((2n + 1)(2n + 3))`.

Source: https://math.stackexchange.com/questions/623327
-/

namespace OMA.S_mse_623327

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 < 5 / 3 := by
  sorry

end OMA.S_mse_623327
