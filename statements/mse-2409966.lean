import Mathlib

/-!
# Re z > 1 implies |1/z - 1/2| < 1/2

The question: if `z` is a complex number with `Re(z) > 1`, prove `|1/z - 1/2| < 1/2`.

Source: https://math.stackexchange.com/questions/2409966
-/

namespace OMA.S_mse_2409966

theorem main : ∀ z : ℂ, 1 < z.re → ‖1 / z - 1 / 2‖ < 1 / 2 := by
  sorry

end OMA.S_mse_2409966
