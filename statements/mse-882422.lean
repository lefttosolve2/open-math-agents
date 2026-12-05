import Mathlib

/-!
# (e^x + e^-x)/2 ≤ e^(x²/2)

The question asks how to prove `(e^x + e^{-x})/2 ≤ e^{x²/2}`.
Formalized here for real `x`.

Source: https://math.stackexchange.com/questions/882422
-/

namespace OMA.S_mse_882422

theorem main : ∀ x : ℝ, (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  sorry

end OMA.S_mse_882422
