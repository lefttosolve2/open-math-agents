import Mathlib

/-!
# If xₙ ≥ 0 and |xₙ − 4| < 4n/(n³ + 1), then √xₙ → 2

The question: `(xₙ)`, `n ≥ 1`, is a sequence of non-negative reals with `|xₙ − 4| < 4n/(n³ + 1)` for every `n ≥ 1`; show `(√xₙ)` converges and find its limit. The limit is `2`. For `n ≥ 1`, `4n/(n³ + 1) ≤ 4/n → 0`, so `xₙ → 4`, and `√` is continuous.

Source: https://math.stackexchange.com/questions/4735839
-/

namespace OMA.S_mse_4735839

theorem main : ∀ x : ℕ → ℝ, (∀ n, 0 ≤ x n) → (∀ n : ℕ, 1 ≤ n → |x n - 4| < 4 * (n : ℝ) / ((n : ℝ) ^ 3 + 1)) → Filter.Tendsto (fun n => Real.sqrt (x n)) Filter.atTop (nhds 2) := by
  sorry

end OMA.S_mse_4735839
