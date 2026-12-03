import Mathlib

/-!
# cos(90°) cos θ + sin(90°) sin θ = sin θ

The question asks for a proof of `cos 90° · cos θ + sin 90° · sin θ = sin θ`.
Formalized here: the identity with `90°` written as `π/2` radians.

Source: https://math.stackexchange.com/questions/389723
-/

namespace OMA.S_mse_389723

theorem main : ∀ θ : ℝ, Real.cos (Real.pi / 2) * Real.cos θ + Real.sin (Real.pi / 2) * Real.sin θ = Real.sin θ := by
  sorry

end OMA.S_mse_389723
