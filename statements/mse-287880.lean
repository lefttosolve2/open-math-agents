import Mathlib

/-!
# ∏_{k=2}^{n} (k² + k + 1)/(k² − k + 1) = (n² + n + 1)/3

The question: prove `∏_{k=2}^{n} (k² + k + 1)/(k² − k + 1) = (n² + n + 1)/3` (for `n ≥ 2`). The product telescopes because `(k + 1)² − (k + 1) + 1 = k² + k + 1`.

Source: https://math.stackexchange.com/questions/287880
-/

namespace OMA.S_mse_287880

theorem main : ∀ n : ℕ, 2 ≤ n → ∏ k ∈ Finset.Icc 2 n, (((k : ℝ) ^ 2 + k + 1) / ((k : ℝ) ^ 2 - k + 1)) = ((n : ℝ) ^ 2 + n + 1) / 3 := by
  sorry

end OMA.S_mse_287880
