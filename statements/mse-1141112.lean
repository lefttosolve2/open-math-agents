import Mathlib

/-!
# (Σ_{k=0}^{n} k⁴)/n⁵ → 1/5

The question: find `lim_{n→∞} (Σ_{k=0}^{n} k⁴)/n⁵`. The limit is `1/5`: `Σ_{k=0}^{n} k⁴ = n(n + 1)(2n + 1)(3n² + 3n − 1)/30`, so for `n ≥ 1` the quotient is `1/5 + 1/(2n) + 1/(3n²) − 1/(30n⁴)`.

Source: https://math.stackexchange.com/questions/1141112
-/

namespace OMA.S_mse_1141112

theorem main : Filter.Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 4) / (n : ℝ) ^ 5) Filter.atTop (nhds (1 / 5)) := by
  sorry

end OMA.S_mse_1141112
