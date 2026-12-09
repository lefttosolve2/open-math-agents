import Mathlib

/-!
# aₙ = 1/(√(n²+1) + n) is decreasing

The question: show that the sequence `aₙ = 1/(√(n²+1) + n)` is decreasing. Stated as `a_{n+1} < a_n` for every `n ∈ ℕ`. The denominator `√(n²+1) + n` is positive and strictly increasing in `n`.

Source: https://math.stackexchange.com/questions/722171
-/

namespace OMA.S_mse_722171

theorem main : ∀ n : ℕ, 1 / (Real.sqrt (((n : ℝ) + 1) ^ 2 + 1) + ((n : ℝ) + 1)) < 1 / (Real.sqrt ((n : ℝ) ^ 2 + 1) + (n : ℝ)) := by
  sorry

end OMA.S_mse_722171
