import Mathlib

/-!
# 1 + x ≤ e^x for all real x

The question asks for a proof of `1 + x ≤ e^x` for all real `x`.
Formalized here: that inequality.

Source: https://math.stackexchange.com/questions/1330815
-/

namespace OMA.S_mse_1330815

theorem main : ∀ x : ℝ, 1 + x ≤ Real.exp x := by
  sorry

end OMA.S_mse_1330815
