import Mathlib

/-!
# sin⁴θ = (3 − 4 cos 2θ + cos 4θ)/8

The question: prove `sin⁴θ = (3 − 4 cos 2θ + cos 4θ)/8`. With `cos 2θ = 2cos²θ − 1` and `cos 4θ = 2cos²2θ − 1` the right side is `(1 − cos²θ)²`, which is `sin⁴θ`.

Source: https://math.stackexchange.com/questions/219651
-/

namespace OMA.S_mse_219651

theorem main : ∀ θ : ℝ, Real.sin θ ^ 4 = (3 - 4 * Real.cos (2 * θ) + Real.cos (4 * θ)) / 8 := by
  sorry

end OMA.S_mse_219651
