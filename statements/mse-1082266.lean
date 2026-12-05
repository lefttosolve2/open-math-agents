import Mathlib

/-!
# sin θ = 2 sin(θ/2) cos(θ/2)

The question asks how to prove `sin θ = 2 sin(θ/2) cos(θ/2)`.
Formalized here: for every real `θ`, `sin θ = 2 * sin (θ / 2) * cos (θ / 2)`.

Source: https://math.stackexchange.com/questions/1082266
-/

namespace OMA.S_mse_1082266

theorem main : ∀ θ : ℝ, Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  sorry

end OMA.S_mse_1082266
