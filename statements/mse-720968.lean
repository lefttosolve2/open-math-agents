import Mathlib

/-!
# (2n + 1)(2n + 2)nⁿ/(n + 1)^(n + 2) → 4/e

The question: why is `lim_{n→∞} (2n + 1)(2n + 2)nⁿ/(n + 1)^(n + 2) = 4/e`? For `n ≥ 1` the term is `(4 − 2/(n + 1))·((1 + 1/n)ⁿ)⁻¹`, and `(1 + 1/n)ⁿ → e`.

Source: https://math.stackexchange.com/questions/720968
-/

namespace OMA.S_mse_720968

theorem main : Filter.Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) * (2 * n + 2) * (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 2)) Filter.atTop (nhds (4 / Real.exp 1)) := by
  sorry

end OMA.S_mse_720968
