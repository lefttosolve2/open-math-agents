import Mathlib

/-!
# 1/2 + ⋯ + 1/n ≤ log n

The question asks to prove `1/2 + 1/3 + ⋯ + 1/n ≤ log n`. Formalized for every `n ≥ 1` (the sum is empty at `n = 1`).

Source: https://math.stackexchange.com/questions/1280996
-/

namespace OMA.S_mse_1280996

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / k ≤ Real.log n := by
  sorry

end OMA.S_mse_1280996
