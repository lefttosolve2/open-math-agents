import Mathlib

/-!
# Is e^x Borel measurable on R?

The question asks whether `e^x` is measurable on `ℝ` with the Borel sigma-algebra. It is.
Formalized here: `Real.exp` is measurable.

Source: https://math.stackexchange.com/questions/582013
-/

namespace OMA.S_mse_582013

theorem main : Measurable Real.exp := by
  sorry

end OMA.S_mse_582013
