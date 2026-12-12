import Mathlib

/-!
# (1 − 1/n²)ⁿ → 1

The question: prove that `lim_{n→∞} (1 − 1/n²)ⁿ = 1`. For `n ≥ 1`, Bernoulli's inequality gives `1 − 1/n ≤ (1 − 1/n²)ⁿ ≤ 1`, and `1 − 1/n → 1`.

Source: https://math.stackexchange.com/questions/800219
-/

namespace OMA.S_mse_800219

theorem main : Filter.Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ) ^ 2) ^ n) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_800219
