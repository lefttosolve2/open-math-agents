import Mathlib

/-!
# The set {x : sin x ≠ x} is open

The question asks to show that `A = {x ∈ ℝ : sin x ≠ x}` is open.
Formalized here: `{x : ℝ | Real.sin x ≠ x}` is open in `ℝ`.

Source: https://math.stackexchange.com/questions/3287448
-/

namespace OMA.S_mse_3287448

theorem main : IsOpen {x : ℝ | Real.sin x ≠ x} := by
  sorry

end OMA.S_mse_3287448
