import Mathlib

/-!
# 1/n + 1/(n + 1) + ⋯ + 1/(2n − 1) ≥ log 2

The question asks to prove `1/n + 1/(n + 1) + ⋯ + 1/(2n − 1) ≥ log 2`.
Formalized here for natural `n ≥ 1`, with the sum written as `∑_{i < n} 1/(n + i)`.

Source: https://math.stackexchange.com/questions/2605841
-/

namespace OMA.S_mse_2605841

theorem main : ∀ n : ℕ, 1 ≤ n → Real.log 2 ≤ ∑ i ∈ Finset.range n, 1 / ((n : ℝ) + i) := by
  sorry

end OMA.S_mse_2605841
