import Mathlib

/-!
# Roots of x² + 2x + 2

The question asks for the roots of `x² + 2x + 2`.
Formalized here: over `ℂ`, the roots are `-1 + i` and `-1 - i`.

Source: https://math.stackexchange.com/questions/56659
-/

namespace OMA.S_mse_56659

theorem main : ∀ z : ℂ, z ^ 2 + 2 * z + 2 = 0 ↔ (z = -1 + Complex.I ∨ z = -1 - Complex.I) := by
  sorry

end OMA.S_mse_56659
