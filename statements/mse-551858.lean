import Mathlib

/-!
# ln x ≥ 1 - 1/x for x > 0

The question asks to show that `ln x ≥ 1 - 1/x` when `x > 0`.
Formalized here for real `x`.

Source: https://math.stackexchange.com/questions/551858
-/

namespace OMA.S_mse_551858

theorem main : ∀ x : ℝ, 0 < x → Real.log x ≥ 1 - 1 / x := by
  sorry

end OMA.S_mse_551858
