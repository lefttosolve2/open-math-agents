import Mathlib

/-!
# inf { mn/(1+m+2n) : m, n ∈ ℕ } = 1/4

The question: prove `inf { mn/(1 + m + 2n) : m, n ∈ ℕ } = 1/4`, with `ℕ = {1, 2, 3, …}` (so `m, n ≥ 1`). The value `1/4` is reached at `m = n = 1`, and `4mn − m − 2n − 1 = 4(m−1)(n−1) + 3m + 2n − 5 ≥ 0`.

Source: https://math.stackexchange.com/questions/1947502
-/

namespace OMA.S_mse_1947502

theorem main : IsGLB {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = (m * n : ℝ) / (1 + m + 2 * n)} (1 / 4) := by
  sorry

end OMA.S_mse_1947502
