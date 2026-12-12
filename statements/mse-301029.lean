import Mathlib

/-!
# 1 + sin x = 2 cos²(45° - x/2)

The question asks to prove the identity `1 + sin x = 2 cos^2(45° - x/2)`.
Formalized here for real `x` in radians, with `45° = π/4`.

Source: https://math.stackexchange.com/questions/301029
-/

namespace OMA.S_mse_301029

theorem main : ∀ x : ℝ, 1 + Real.sin x = 2 * Real.cos (Real.pi / 4 - x / 2) ^ 2 := by
  sorry

end OMA.S_mse_301029
