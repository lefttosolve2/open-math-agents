import Mathlib

/-!
# 2 sin²80° − sin 70° = 1

The question: prove `2 sin²(80°) − sin(70°) = 1`. Stated in radians (`80° = 4π/9`, `70° = 7π/18`). `2 sin²80° = 1 − cos 160° = 1 + cos 20°` and `sin 70° = cos 20°`.

Source: https://math.stackexchange.com/questions/1315025
-/

namespace OMA.S_mse_1315025

theorem main : 2 * Real.sin (4 * Real.pi / 9) ^ 2 - Real.sin (7 * Real.pi / 18) = 1 := by
  sorry

end OMA.S_mse_1315025
