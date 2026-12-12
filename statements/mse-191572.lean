import Mathlib

/-!
# i^i is a real number

The question asks for a proof that `i^i` is real.
Formalized here: `i^i` (principal branch) equals the complex number `exp(-π/2)`, a real number.

Source: https://math.stackexchange.com/questions/191572
-/

namespace OMA.S_mse_191572

theorem main : ∃ r : ℝ, Complex.I ^ Complex.I = (r : ℂ) := by
  sorry

end OMA.S_mse_191572
