import Mathlib

/-!
# lim 2n/(n+1) = 2

The question asks to formally prove that `lim 2n/(n+1) = 2`.
Formalized here as convergence of the real sequence.

Source: https://math.stackexchange.com/questions/2917310
-/

namespace OMA.S_mse_2917310

theorem main : Filter.Tendsto (fun n : ℕ => 2 * (n : ℝ) / (n + 1)) Filter.atTop (nhds 2) := by
  sorry

end OMA.S_mse_2917310
