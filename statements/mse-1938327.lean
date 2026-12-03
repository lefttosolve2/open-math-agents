import Mathlib

/-!
# |e^z| ≥ e^(-|z|)

The question asks for a proof that the absolute value of `e^z` is at least `e^(-|z|)`.
Formalized here: for complex `z`.

Source: https://math.stackexchange.com/questions/1938327
-/

namespace OMA.S_mse_1938327

theorem main : ∀ z : ℂ, Real.exp (-‖z‖) ≤ ‖Complex.exp z‖ := by
  sorry

end OMA.S_mse_1938327
