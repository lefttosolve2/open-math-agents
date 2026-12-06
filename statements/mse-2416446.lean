import Mathlib

/-!
# ∑_{n=m+1}^∞ 1/n² ≤ 1/m

The question: prove `∑_{n=m+1}^∞ 1/n² ≤ 1/m` (for `m ≥ 1`). The sum is reindexed as `∑_{n≥0} 1/(n + m + 1)²`. Each term satisfies `1/(k + 1)² ≤ 1/k − 1/(k + 1)` for `k = n + m`, so every partial sum is at most `1/m − 1/(N + m) ≤ 1/m`.

Source: https://math.stackexchange.com/questions/2416446
-/

namespace OMA.S_mse_2416446

theorem main : ∀ m : ℕ, 1 ≤ m → ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + m + 1) ^ 2 ≤ 1 / (m : ℝ) := by
  sorry

end OMA.S_mse_2416446
