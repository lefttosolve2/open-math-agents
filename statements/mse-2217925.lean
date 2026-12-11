import Mathlib

/-!
# cos⁴θ = (cos 4θ + 4 cos 2θ + 3)/8

The question: show `cos⁴θ = (1/8)(cos 4θ + 4 cos 2θ + 3)`. Use `cos 4θ = 2cos²2θ − 1` and `cos 2θ = 2cos²θ − 1`.

Source: https://math.stackexchange.com/questions/2217925
-/

namespace OMA.S_mse_2217925

theorem main : ∀ θ : ℝ, Real.cos θ ^ 4 = 1 / 8 * (Real.cos (4 * θ) + 4 * Real.cos (2 * θ) + 3) := by
  sorry

end OMA.S_mse_2217925
