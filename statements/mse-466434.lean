import Mathlib

/-!
# A non-constant unit in Z_4[X]

The question asks for a polynomial of positive degree in `Z_4[X]` that is a unit.
Formalized here as existence of such a polynomial in `Polynomial (ZMod 4)`.

Source: https://math.stackexchange.com/questions/466434
-/

namespace OMA.S_mse_466434

theorem main : ∃ p : Polynomial (ZMod 4), 0 < p.natDegree ∧ IsUnit p := by
  sorry

end OMA.S_mse_466434
