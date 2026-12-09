import Mathlib

/-!
# (1 + 1/2 + ⋯ + 1/2ⁿ)/(1 + 1/3 + ⋯ + 1/3ⁿ) → 4/3

The question: find `lim_{n→∞} (1 + 1/2 + 1/4 + ⋯ + 1/2ⁿ)/(1 + 1/3 + 1/9 + ⋯ + 1/3ⁿ)`. The numerator tends to `2` and the denominator to `3/2`, so the limit is `4/3`.

Source: https://math.stackexchange.com/questions/1349811
-/

namespace OMA.S_mse_1349811

theorem main : Filter.Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k) / (∑ k ∈ Finset.range (n + 1), (1 / 3 : ℝ) ^ k)) Filter.atTop (nhds (4 / 3)) := by
  sorry

end OMA.S_mse_1349811
