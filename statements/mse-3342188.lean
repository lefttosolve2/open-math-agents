import Mathlib

/-!
# 1² + ⋯ + (n - 1)² < n³/3 < 1² + ⋯ + n²

The question asks to prove `1² + 2² + ⋯ + (n - 1)² < n³/3 < 1² + 2² + ⋯ + n²`. Formalized over `ℝ` for every `n ≥ 1` (the poster starts the induction at `n = 2`; the case `n = 1` also holds).

Source: https://math.stackexchange.com/questions/3342188
-/

namespace OMA.S_mse_3342188

theorem main : ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.Icc 1 (n - 1), (k : ℝ) ^ 2) < (n : ℝ) ^ 3 / 3 ∧ (n : ℝ) ^ 3 / 3 < ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 := by
  sorry

end OMA.S_mse_3342188
