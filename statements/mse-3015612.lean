import Mathlib

/-!
# 1/(n + n^2) tends to 0

The question asks whether the proof that `1/(n + n^2) → 0` is the same as for `1/n`.
Formalized here: `1 / (n + n^2)` tends to `0`, via comparison with `1/n`.

Source: https://math.stackexchange.com/questions/3015612
-/

namespace OMA.S_mse_3015612

theorem main : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + (n : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_3015612
