import Mathlib

/-!
# Harmonic ≤ geometric ≤ arithmetic mean for two positive reals

The question asks to prove `2xy/(x+y) ≤ √(xy) ≤ (x+y)/2`.
Formalized here for positive reals `x y`.

Source: https://math.stackexchange.com/questions/543253
-/

namespace OMA.S_mse_543253

theorem main : ∀ x y : ℝ, 0 < x → 0 < y → 2 * x * y / (x + y) ≤ Real.sqrt (x * y) ∧ Real.sqrt (x * y) ≤ (x + y) / 2 := by
  sorry

end OMA.S_mse_543253
