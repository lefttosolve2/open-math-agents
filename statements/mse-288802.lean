import Mathlib

/-!
# (1/n)(cos 1 + cos(1/2) + ⋯ + cos(1/n)) → 1

The question: compute `lim_{n→∞} (1/n)(cos 1 + cos(1/2) + ⋯ + cos(1/n))`. The limit is `1`: `cos(1/k) → cos 0 = 1`, and the Cesàro means of a convergent sequence converge to the same limit.

Source: https://math.stackexchange.com/questions/288802
-/

namespace OMA.S_mse_288802

theorem main : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, Real.cos (1 / (k : ℝ))) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_288802
