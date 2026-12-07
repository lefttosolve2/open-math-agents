import Mathlib

/-!
# xₙ = (−1)ⁿ(3n + 2)/(n + 1) diverges

The question: prove that `xₙ = (−1)ⁿ(3n + 2)/(n + 1)` is divergent, using `(3n + 2)/(n + 1) → 3`. The even terms tend to `3` and the odd terms to `−3`, so no limit exists.

Source: https://math.stackexchange.com/questions/4370323
-/

namespace OMA.S_mse_4370323

theorem main : ¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => (-1 : ℝ) ^ n * ((3 * (n : ℝ) + 2) / ((n : ℝ) + 1))) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_4370323
