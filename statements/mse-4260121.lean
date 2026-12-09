import Mathlib

/-!
# sin(log n + n⁵ + e^{n²})/n → 0

The question: prove that `xₙ = sin(log n + n⁵ + e^{n²})/n` tends to `0`. Since `|sin| ≤ 1`, `|xₙ| ≤ 1/n`.

Source: https://math.stackexchange.com/questions/4260121
-/

namespace OMA.S_mse_4260121

theorem main : Filter.Tendsto (fun n : ℕ => Real.sin (Real.log n + (n : ℝ) ^ 5 + Real.exp ((n : ℝ) ^ 2)) / n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_4260121
