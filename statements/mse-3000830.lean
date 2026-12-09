import Mathlib

/-!
# (n + 3)/(n² − 3) → 0

The question: prove `(n + 3)/(n² − 3) → 0` and check an attempt that bounded the denominator. For `n ≥ 2`, dividing top and bottom by `n²` gives `(1/n + 3/n²)/(1 − 3/n²)`, which tends to `0/1`.

Source: https://math.stackexchange.com/questions/3000830
-/

namespace OMA.S_mse_3000830

theorem main : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 3) / ((n : ℝ) ^ 2 - 3)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_3000830
