import Mathlib

/-!
# x²/4 ≤ e^{x−2} for x ≥ 0

The question asks to prove that `x²/4 ≤ e^{x − 2}` for all `x ≥ 0`.

Source: https://math.stackexchange.com/questions/1920758
-/

namespace OMA.S_mse_1920758

theorem main : ∀ x : ℝ, 0 ≤ x → x ^ 2 / 4 ≤ Real.exp (x - 2) := by
  sorry

end OMA.S_mse_1920758
