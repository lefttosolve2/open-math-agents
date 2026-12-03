import Mathlib

/-!
# sin(1/n) tends to 0

The question asks for a proof that `sin(1/n) → 0` as `n → ∞`.
Formalized here: `Real.sin (1 / n)` tends to `0` along the naturals.

Source: https://math.stackexchange.com/questions/403210
-/

namespace OMA.S_mse_403210

theorem main : Filter.Tendsto (fun n : ℕ => Real.sin (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_403210
