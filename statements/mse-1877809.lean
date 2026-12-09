import Mathlib

/-!
# 1/√(n² + 1) + 1/√(n² + 2) + ⋯ + 1/√(n² + n) → 1

The question: prove `lim_{n→∞} (1/√(n² + 1) + ⋯ + 1/√(n² + n)) = 1`. Each of the `n` terms lies between `1/√(n² + n)` and `1/n`, so the sum lies between `n/√(n² + n) = 1/√(1 + 1/n)` and `1`; squeeze.

Source: https://math.stackexchange.com/questions/1877809
-/

namespace OMA.S_mse_1877809

theorem main : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt ((n : ℝ) ^ 2 + k)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_1877809
