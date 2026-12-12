import Mathlib

/-!
# Triangle inequality for complex numbers: |z₁ - z₂| ≤ |z₁| + |z₂|

The question asks to prove `|z₁ - z₂| ≤ |z₁| + |z₂|` for complex numbers.
Formalized here with the norm on `ℂ`.

Source: https://math.stackexchange.com/questions/293956
-/

namespace OMA.S_mse_293956

theorem main : ∀ z w : ℂ, ‖z - w‖ ≤ ‖z‖ + ‖w‖ := by
  sorry

end OMA.S_mse_293956
