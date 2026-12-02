import Mathlib

/-!
# (n+1)^(1/ln(n+1)) → e

The question asks how to show that `a_n = (n+1)^(1/ln(n+1))` tends to `e` as `n → ∞`.
Formalized here: the real sequence `n ↦ ((n : ℝ) + 1) ^ (1 / Real.log ((n : ℝ) + 1))` tends to `Real.exp 1`.

Source: https://math.stackexchange.com/questions/1820204
-/

namespace OMA.S_mse_1820204

theorem main : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / Real.log ((n : ℝ) + 1))) Filter.atTop
    (nhds (Real.exp 1)) := by
  sorry

end OMA.S_mse_1820204
