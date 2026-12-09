import Mathlib

/-!
# (n/(n + 1))ⁿ → 1/e

The question: find `lim_{n→∞} (n/(n + 1))ⁿ`. The limit is `1/e = e⁻¹`. For `n ≥ 1`, `(n/(n + 1))ⁿ = 1/(1 + 1/n)ⁿ` and `(1 + 1/n)ⁿ → e`.

Source: https://math.stackexchange.com/questions/596771
-/

namespace OMA.S_mse_596771

theorem main : Filter.Tendsto (fun n : ℕ => ((n : ℝ) / (n + 1)) ^ n) Filter.atTop (nhds (Real.exp (-1))) := by
  sorry

end OMA.S_mse_596771
