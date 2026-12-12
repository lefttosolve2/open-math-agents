import Mathlib

/-!
# n²/(n + 1)² + (n + 1)²/(n + 2)² → 2

The question: prove that `aₙ = n²/(n + 1)² + (n + 1)²/(n + 2)²` converges to `2`. Sequences are indexed from `0`. `n/(n + 1) → 1` and `(n + 1)/(n + 2) → 1`, so each square tends to `1`.

Source: https://math.stackexchange.com/questions/4575297
-/

namespace OMA.S_mse_4575297

theorem main : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 2) ^ 2) Filter.atTop (nhds 2) := by
  sorry

end OMA.S_mse_4575297
