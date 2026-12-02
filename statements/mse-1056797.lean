import Mathlib

/-!
# If x > 0 then sqrt x > 0

The question asks to prove that `sqrt x > 0` when `x > 0`.
Formalized here for real `x`.

Source: https://math.stackexchange.com/questions/1056797
-/

namespace OMA.S_mse_1056797

theorem main : ∀ x : ℝ, 0 < x → 0 < Real.sqrt x := by
  sorry

end OMA.S_mse_1056797
