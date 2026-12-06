import Mathlib

/-!
# sin 45° + sin 15° = sin 75°

The question: prove `sin 45° + sin 15° = sin 75°`. Stated in radians. Write `15° = 45° − 30°` and `75° = 45° + 30°`; then `sin 75° − sin 15° = 2 cos 45° sin 30° = cos 45° = sin 45°`.

Source: https://math.stackexchange.com/questions/1247110
-/

namespace OMA.S_mse_1247110

theorem main : Real.sin (Real.pi / 4) + Real.sin (Real.pi / 12) = Real.sin (5 * Real.pi / 12) := by
  sorry

end OMA.S_mse_1247110
