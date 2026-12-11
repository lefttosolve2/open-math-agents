import Mathlib

/-!
# x³ - 3x² + 4x - 2 is not a product of real linear factors

The question asks to prove that `x^3 - 3x^2 + 4x - 2` cannot be written as a product of degree-one polynomials with real coefficients.
Formalized here for the monic form: there are no real `a b c` with `x^3 - 3x^2 + 4x - 2 = (x-a)(x-b)(x-c)` for all real `x`.

Source: https://math.stackexchange.com/questions/1052706
-/

namespace OMA.S_mse_1052706

theorem main : ¬ ∃ a b c : ℝ, ∀ x : ℝ, x ^ 3 - 3 * x ^ 2 + 4 * x - 2 = (x - a) * (x - b) * (x - c) := by
  sorry

end OMA.S_mse_1052706
