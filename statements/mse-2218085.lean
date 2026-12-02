import Mathlib

/-!
# cos 4θ - 4 cos 2θ = 8 sin^4 θ - 3

The question asks for a proof of the identity `cos(4θ) - 4 cos(2θ) = 8 sin^4 θ - 3`.
Formalized here: for every real `θ`, `cos (4 * θ) - 4 * cos (2 * θ) = 8 * sin θ ^ 4 - 3`.

Source: https://math.stackexchange.com/questions/2218085
-/

namespace OMA.S_mse_2218085

theorem main : ∀ θ : ℝ, Real.cos (4 * θ) - 4 * Real.cos (2 * θ) = 8 * Real.sin θ ^ 4 - 3 := by
  sorry

end OMA.S_mse_2218085
