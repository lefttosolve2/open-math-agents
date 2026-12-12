import Mathlib

/-!
# | |z1| - |z2| | ≤ |z1 + z2|

The question asks how to prove `||z1| - |z2|| ≤ |z1 + z2|`.
Formalized here: for complex `z1, z2`.

Source: https://math.stackexchange.com/questions/825954
-/

namespace OMA.S_mse_825954

theorem main : ∀ z1 z2 : ℂ, |‖z1‖ - ‖z2‖| ≤ ‖z1 + z2‖ := by
  sorry

end OMA.S_mse_825954
