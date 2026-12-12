import Mathlib

/-!
# z <= 2(z + 1 - log z) - (4 - 2 log 2) for z > 0

The question asks to prove `z ≤ 2(z + 1 - log z) - (4 - 2 log 2)` for all `z > 0`.
Formalized here over `ℝ` with the natural logarithm `Real.log`.

Source: https://math.stackexchange.com/questions/1312573
-/

namespace OMA.S_mse_1312573

theorem main : ∀ z : ℝ, 0 < z → z ≤ 2 * (z + 1 - Real.log z) - (4 - 2 * Real.log 2) := by
  sorry

end OMA.S_mse_1312573
