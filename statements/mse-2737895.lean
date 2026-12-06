import Mathlib

/-!
# (2n² + 10n + 5)/n² → 2

The question: find `lim_{n→∞} (2n² + 10n + 5)/n²` and prove it. The limit is `2`: for `n ≥ 1` the term equals `2 + 10/n + 5/n²`, and `1/n → 0`.

Source: https://math.stackexchange.com/questions/2737895
-/

namespace OMA.S_mse_2737895

theorem main : Filter.Tendsto (fun n : ℕ => (2 * (n : ℝ) ^ 2 + 10 * n + 5) / (n : ℝ) ^ 2) Filter.atTop (nhds 2) := by
  sorry

end OMA.S_mse_2737895
