import Mathlib

/-!
# Σ_{n ≥ 1} n/(n⁴ + n² + 1) = 1/2

The question: evaluate `Σ_{n=1}^{∞} n/(n⁴ + n² + 1)`. The sum is `1/2`; the series is indexed from `n = 0` here, whose term is `0`. Since `n⁴ + n² + 1 = (n² − n + 1)(n² + n + 1)`, the term is `(1/2)(1/(n² − n + 1) − 1/((n + 1)² − (n + 1) + 1))`, so the partial sums are `(1/2)(1 − 1/(N² − N + 1))`.

Source: https://math.stackexchange.com/questions/571973
-/

namespace OMA.S_mse_571973

theorem main : HasSum (fun n : ℕ => (n : ℝ) / ((n : ℝ) ^ 4 + (n : ℝ) ^ 2 + 1)) (1 / 2) := by
  sorry

end OMA.S_mse_571973
