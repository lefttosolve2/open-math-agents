import Mathlib

/-!
# 1/n + 1/(n+1) + ⋯ + 1/n² ≥ 1

The question: prove that `1/n + 1/(n + 1) + 1/(n + 2) + ⋯ + 1/n² ≥ 1` for all natural numbers `n` (taken as `n ≥ 1`).

Source: https://math.stackexchange.com/questions/1141157
-/

namespace OMA.S_mse_1141157

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc n (n ^ 2), (1 : ℝ) / k ≥ 1 := by
  sorry

end OMA.S_mse_1141157
