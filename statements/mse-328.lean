import Mathlib

/-!
# sin 2θ = 2 tan θ / (1 + tan² θ)

The question asks for a proof that `sin 2θ = 2 tan θ / (1 + tan² θ)`.
Formalized here: for every real `θ` with `cos θ ≠ 0` (so that `tan θ` is defined), `sin (2 * θ) = 2 * tan θ / (1 + tan θ ^ 2)`.

Source: https://math.stackexchange.com/questions/328
-/

namespace OMA.S_mse_328

theorem main : ∀ θ : ℝ, Real.cos θ ≠ 0 → Real.sin (2 * θ) = 2 * Real.tan θ / (1 + Real.tan θ ^ 2) := by
  sorry

end OMA.S_mse_328
