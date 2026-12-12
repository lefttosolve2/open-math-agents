import Mathlib

/-!
# Solving 2^x < 3/4

The question asks how to solve `2^x < 3/4`.
Formalized here: `2^x < 3/4` iff `x < log_2 (3/4)`.

Source: https://math.stackexchange.com/questions/1225767
-/

namespace OMA.S_mse_1225767

theorem main : ∀ x : ℝ, (2 : ℝ) ^ x < 3 / 4 ↔ x < Real.logb 2 (3 / 4) := by
  sorry

end OMA.S_mse_1225767
