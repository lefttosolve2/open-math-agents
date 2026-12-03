import Mathlib

/-!
# e^x > 1 iff x > 0, and 0 < e^x < 1 iff x < 0

The question asks about `e^x > 1` and `0 < e^x < 1`.
Formalized here: `1 < e^x ↔ 0 < x` and `e^x < 1 ↔ x < 0`.

Source: https://math.stackexchange.com/questions/1114901
-/

namespace OMA.S_mse_1114901

theorem main : ∀ x : ℝ, (1 < Real.exp x ↔ 0 < x) ∧ (Real.exp x < 1 ↔ x < 0) := by
  sorry

end OMA.S_mse_1114901
