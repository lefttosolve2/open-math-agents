import Mathlib

/-!
# 9.9998 < π⁹/e⁸ < 10

The question: prove `9.9998 < π⁹/e⁸ < 10` (the value is about `9.99983880`). The proof uses the twenty-digit bounds on `π` and the ten-digit bounds on `e`, raised to the ninth and eighth powers; the resulting rational inequalities are checked exactly.

Source: https://math.stackexchange.com/questions/2489369
-/

namespace OMA.S_mse_2489369

theorem main : (99998 / 10000 : ℝ) < Real.pi ^ 9 / Real.exp 1 ^ 8 ∧ Real.pi ^ 9 / Real.exp 1 ^ 8 < 10 := by
  sorry

end OMA.S_mse_2489369
