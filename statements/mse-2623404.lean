import Mathlib

/-!
# ∑_{k ≥ 2} 1/((2k+1)(2k+5)) = 3/35

The question: prove the convergence of `∑_{k=2}^∞ 1/((2k+1)(2k+5))` and find its value. With `k = n + 2`, `1/((2k+1)(2k+5)) = (1/4)(1/(2k+1) − 1/(2k+5))`, the partial sum over `n < N` is `(1/4)(1/5 + 1/7 − 1/(2N+5) − 1/(2N+7))`, and the sum is `(1/4)(1/5 + 1/7) = 3/35`.

Source: https://math.stackexchange.com/questions/2623404
-/

namespace OMA.S_mse_2623404

theorem main : HasSum (fun n : ℕ => 1 / ((2 * ((n : ℝ) + 2) + 1) * (2 * ((n : ℝ) + 2) + 5))) (3 / 35) := by
  sorry

end OMA.S_mse_2623404
