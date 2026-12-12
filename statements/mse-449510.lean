import Mathlib

/-!
# Σ n/(1 + n² + n⁴) = 1/2

The question: find the sum `1/(1 + 1² + 1⁴) + 2/(1 + 2² + 2⁴) + 3/(1 + 3² + 3⁴) + ⋯`. Stated as an infinite series over `n = 1, 2, 3, …` (indexed from `k = 0` with `n = k + 1`): it converges to `1/2`. Since `n⁴ + n² + 1 = (n² − n + 1)(n² + n + 1)`, the `n`-th term is `(1/(n² − n + 1) − 1/(n² + n + 1))/2`, the series telescopes, and the `N`-th partial sum is `(1 − 1/(N² + N + 1))/2`.

Source: https://math.stackexchange.com/questions/449510
-/

namespace OMA.S_mse_449510

theorem main : HasSum (fun k : ℕ => ((k : ℝ) + 1) / (1 + ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) ^ 4)) (1 / 2) := by
  sorry

end OMA.S_mse_449510
