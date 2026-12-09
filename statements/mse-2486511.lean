import Mathlib

/-!
# ∑_{i=1}^n 3/(i² + 3i) = 11/6 − 1/(n+1) − 1/(n+2) − 1/(n+3)

The question: using induction, find an explicit formula for `∑_{i=1}^n 3/(i² + 3i)`. The formula is `11/6 − 1/(n+1) − 1/(n+2) − 1/(n+3)`, from `3/(i(i+3)) = 1/i − 1/(i+3)`. Proved by induction on `n`; the case `n = 0` (empty sum) also holds.

Source: https://math.stackexchange.com/questions/2486511
-/

namespace OMA.S_mse_2486511

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (3 : ℝ) / ((i : ℝ) ^ 2 + 3 * i) = 11 / 6 - 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) := by
  sorry

end OMA.S_mse_2486511
