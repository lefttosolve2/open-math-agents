import Mathlib

/-!
# sin 2α cos α + cos 2α sin α = sin 4α cos α − cos 4α sin α

The question: show `sin 2α cos α + cos 2α sin α = sin 4α cos α − cos 4α sin α`. Both sides equal `sin 3α`, by the addition and subtraction formulas.

Source: https://math.stackexchange.com/questions/453442
-/

namespace OMA.S_mse_453442

theorem main : ∀ a : ℝ, Real.sin (2 * a) * Real.cos a + Real.cos (2 * a) * Real.sin a = Real.sin (4 * a) * Real.cos a - Real.cos (4 * a) * Real.sin a := by
  sorry

end OMA.S_mse_453442
