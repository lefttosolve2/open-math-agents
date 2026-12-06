import Mathlib

/-!
# (sin 20° + cos 20°)²/cos 40° = cot 25°

The question: prove `(sin 20° + cos 20°)²/cos 40° = cot 25°`. Stated in radians (`20° = π/9`, `40° = 2π/9`, `25° = 5π/36`). The numerator is `1 + sin 40° = 1 + cos 50° = 2cos² 25°` and the denominator is `cos 40° = sin 50° = 2 sin 25° cos 25°`.

Source: https://math.stackexchange.com/questions/2312805
-/

namespace OMA.S_mse_2312805

theorem main : (Real.sin (Real.pi / 9) + Real.cos (Real.pi / 9)) ^ 2 / Real.cos (2 * Real.pi / 9) = Real.cot (5 * Real.pi / 36) := by
  sorry

end OMA.S_mse_2312805
