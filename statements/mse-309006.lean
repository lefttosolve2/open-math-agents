import Mathlib

/-!
# 3/(1·2) − 5/(2·3) + 7/(3·4) − ⋯ converges to 1

The question: does `3/(1·2) − 5/(2·3) + 7/(3·4) − ⋯` converge, and to what? Its `n`-th term (from `n = 0`) is `(−1)ⁿ(2n + 3)/((n + 1)(n + 2)) = (−1)ⁿ(1/(n + 1) + 1/(n + 2))`, the partial sums telescope to `1 − (−1)ᴺ/(N + 1)`, and the series converges to `1`. The convergence is conditional, so it is stated as the limit of the partial sums.

Source: https://math.stackexchange.com/questions/309006
-/

namespace OMA.S_mse_309006

theorem main : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * (2 * n + 3) / ((n + 1) * (n + 2))) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_309006
