import Mathlib

/-!
# sin 54° sin 66° = sin 48° sin 96°

The question: prove `sin 54° sin 66° = sin 48° sin 96°`. Angles are in radians (`54° = 3π/10`, `66° = 11π/30`, `48° = 4π/15`, `96° = 8π/15`). Product-to-sum turns twice the two sides into `cos 12° + 1/2` and `cos 48° + cos 36°`; then `cos 12° − cos 48° = 2 sin 30° sin 18° = sin 18° = 2cos²36° − 1`, and `cos 36° = (1 + √5)/4` closes it.

Source: https://math.stackexchange.com/questions/1891212
-/

namespace OMA.S_mse_1891212

theorem main : Real.sin (3 * Real.pi / 10) * Real.sin (11 * Real.pi / 30) = Real.sin (4 * Real.pi / 15) * Real.sin (8 * Real.pi / 15) := by
  sorry

end OMA.S_mse_1891212
