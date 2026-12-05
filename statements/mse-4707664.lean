import Mathlib

/-!
# e^{x²/2} − x ≥ 0 for all real x

The question asks to prove that `f(x) := e^{x²/2} − x ≥ 0` for all `x`.
Formalized here for every real `x`.

Source: https://math.stackexchange.com/questions/4707664
-/

namespace OMA.S_mse_4707664

theorem main : ∀ x : ℝ, Real.exp (x ^ 2 / 2) - x ≥ 0 := by
  sorry

end OMA.S_mse_4707664
