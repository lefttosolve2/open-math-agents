import Mathlib

/-!
# Solving log x = x - 1

The question asks to solve `log x = x - 1`.
Formalized here for `x > 0`: the only solution is `x = 1`.

Source: https://math.stackexchange.com/questions/945947
-/

namespace OMA.S_mse_945947

theorem main : ∀ x : ℝ, 0 < x → (Real.log x = x - 1 ↔ x = 1) := by
  sorry

end OMA.S_mse_945947
