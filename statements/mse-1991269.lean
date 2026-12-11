import Mathlib

/-!
# √(n + √n) is irrational for every positive integer n

The question: prove that `√(n + √n)` is irrational for every `n ∈ ℕ`, with `ℕ` starting at `1` (for `n = 0` the value is `0`). If `√(n + √n) = q` is rational, then `√n = q² − n` is rational, so `n = k²` and `√n = k`; then `√(k² + k)` is rational, so `k² + k` is a perfect square `j²`, impossible since `k² < k² + k < (k+1)²`.

Source: https://math.stackexchange.com/questions/1991269
-/

namespace OMA.S_mse_1991269

theorem main : ∀ n : ℕ, 1 ≤ n → Irrational (Real.sqrt (n + Real.sqrt n)) := by
  sorry

end OMA.S_mse_1991269
