import Mathlib

/-!
# sin 40° · sin 50° = ½ cos 10°

The question: prove `sin 40° · sin 50° = ½ cos 10°`. Angles are written in radians (`d° = dπ/180`). Since `sin 50° = cos 40°` and `cos 10° = sin 80°`, the left side is `sin 40° cos 40° = ½ sin 80°`.

Source: https://math.stackexchange.com/questions/1963056
-/

namespace OMA.S_mse_1963056

theorem main : Real.sin (40 * Real.pi / 180) * Real.sin (50 * Real.pi / 180) = Real.cos (10 * Real.pi / 180) / 2 := by
  sorry

end OMA.S_mse_1963056
