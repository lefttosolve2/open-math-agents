import Mathlib

/-!
# a + 1/a >= 2 for a > 0

The question asks for an alternative proof that `a + 1/a ≥ 2` for `a > 0`.
Formalized here: that inequality for real `a`.

Source: https://math.stackexchange.com/questions/1998228
-/

namespace OMA.S_mse_1998228

theorem main : ∀ a : ℝ, 0 < a → 2 ≤ a + 1 / a := by
  sorry

end OMA.S_mse_1998228
