import Mathlib

/-!
# Σ n²/n! = 2e

The question: evaluate `Σ_{n≥1} n²/n!`. The sum is `2e`: for `n ≥ 2`, `n²/n! = 1/(n − 2)! + 1/(n − 1)!`, and the first two terms are `0` and `1`. The sum is indexed from `n = 0`; that term is `0`.

Source: https://math.stackexchange.com/questions/2979659
-/

namespace OMA.S_mse_2979659

theorem main : HasSum (fun n : ℕ => (n : ℝ) ^ 2 / (n.factorial : ℝ)) (2 * Real.exp 1) := by
  sorry

end OMA.S_mse_2979659
