import Mathlib

/-!
# (2n + sin n)/(n + 2) → 2

The question: prove that `(2n + sin n)/(n + 2)` converges to `2`. The distance to `2` is `|sin n − 4|/(n + 2) ≤ 5/(n + 2)`, which tends to `0`.

Source: https://math.stackexchange.com/questions/2948504
-/

namespace OMA.S_mse_2948504

theorem main : Filter.Tendsto (fun n : ℕ => (2 * (n : ℝ) + Real.sin n) / ((n : ℝ) + 2)) Filter.atTop (nhds 2) := by
  sorry

end OMA.S_mse_2948504
