import Mathlib

/-!
# (cos³x - sin³x)/(cos x - sin x) = 1 + (1/2) sin 2x

The question asks to prove `(cos³x - sin³x)/(cos x - sin x) = 1 + ½ sin 2x`.
Formalized here for real `x` with `cos x ≠ sin x`.

Source: https://math.stackexchange.com/questions/102299
-/

namespace OMA.S_mse_102299

theorem main : ∀ x : ℝ, Real.cos x ≠ Real.sin x → (Real.cos x ^ 3 - Real.sin x ^ 3) / (Real.cos x - Real.sin x) = 1 + 1 / 2 * Real.sin (2 * x) := by
  sorry

end OMA.S_mse_102299
