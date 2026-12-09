import Mathlib

/-!
# Σ_{i=1}^{n} (2/n)[(3i/n)³ + 5i/n + 2] → 45/2

The question: evaluate `lim_{n→∞} Σ_{i=1}^{n} (2/n)[(3i/n)³ + 5i/n + 2]`. The limit is `45/2`: with `Σ i³ = (n(n+1)/2)²` and `Σ i = n(n+1)/2`, the sum equals `(27/2)(1 + 1/n)² + 5(1 + 1/n) + 4`.

Source: https://math.stackexchange.com/questions/564960
-/

namespace OMA.S_mse_564960

theorem main : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.Icc 1 n, 2 / (n : ℝ) * ((3 * (i : ℝ) / n) ^ 3 + 5 * (i : ℝ) / n + 2)) Filter.atTop (nhds (45 / 2)) := by
  sorry

end OMA.S_mse_564960
