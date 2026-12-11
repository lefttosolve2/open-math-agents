import Mathlib

/-!
# cos(π/7) − cos(2π/7) + cos(3π/7) = 1/2

The question: prove `cos(π/7) − cos(2π/7) + cos(3π/7) = 1/2`. With `θ = π/7`, multiplying by `2 sin θ` telescopes to `sin θ`, using `sin 4θ = sin 3θ`.

Source: https://math.stackexchange.com/questions/347112
-/

namespace OMA.S_mse_347112

theorem main : Real.cos (Real.pi / 7) - Real.cos (2 * Real.pi / 7) + Real.cos (3 * Real.pi / 7) = 1 / 2 := by
  sorry

end OMA.S_mse_347112
