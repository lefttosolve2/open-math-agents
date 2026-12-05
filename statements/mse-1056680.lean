import Mathlib

/-!
# (n^2 + 1)/(n + 2) diverges to infinity

The question asks to prove that the sequence `(n^2 + 1)/(n + 2)`, `n ≥ 1`, diverges to `∞`.
Formalized here as `Filter.Tendsto … atTop atTop` for the real sequence indexed by `ℕ` (the value at `n = 0` does not affect the limit).

Source: https://math.stackexchange.com/questions/1056680
-/

namespace OMA.S_mse_1056680

theorem main : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 + 1) / ((n : ℝ) + 2)) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mse_1056680
