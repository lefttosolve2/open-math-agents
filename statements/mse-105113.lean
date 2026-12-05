import Mathlib

/-!
# Linear maps ℝ → ℝ are bijective or zero

The question asks to show that a linear map `ℝ → ℝ` is either bijective or the zero map.
Formalized here for `ℝ →ₗ[ℝ] ℝ`.

Source: https://math.stackexchange.com/questions/105113
-/

namespace OMA.S_mse_105113

theorem main : ∀ f : ℝ →ₗ[ℝ] ℝ, Function.Bijective f ∨ f = 0 := by
  sorry

end OMA.S_mse_105113
