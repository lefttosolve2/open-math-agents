import Mathlib

/-!
# X_n = sin 1/2 + sin 2/2² + ⋯ + sin n/2ⁿ converges

The question: prove (by the Cauchy criterion) that `X_n = sin(1)/2 + sin(2)/2² + ⋯ + sin(n)/2ⁿ` converges. Stated as the existence of a limit of the partial sums, written `∑_{k<n} sin(k+1)/2^{k+1}`. `|sin(k+1)/2^{k+1}| ≤ (1/2)^k`, so the series converges absolutely by comparison with a geometric series.

Source: https://math.stackexchange.com/questions/1528399
-/

namespace OMA.S_mse_1528399

theorem main : ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, Real.sin ((k : ℝ) + 1) / 2 ^ (k + 1)) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_1528399
