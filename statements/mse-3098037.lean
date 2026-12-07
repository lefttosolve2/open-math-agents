import Mathlib

/-!
# (n² − 1)/(2n² + 3) → 1/2 and 1/ln(n + 1) → 0

The question: prove `lim (n² − 1)/(2n² + 3) = 1/2` and `lim 1/ln(n + 1) = 0` (the post asks for the ε-definition; the statement records the two limits). For `n > 0` the first term is `(1 − 1/n²)/(2 + 3/n²)`. For the second, `ln(n + 1) → ∞`.

Source: https://math.stackexchange.com/questions/3098037
-/

namespace OMA.S_mse_3098037

theorem main : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 - 1) / (2 * (n : ℝ) ^ 2 + 3)) Filter.atTop (nhds (1 / 2)) ∧ Filter.Tendsto (fun n : ℕ => 1 / Real.log ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_3098037
