import Mathlib

/-!
# tan 70° = tan 20° + 2 tan 50°

The question: prove `tan 70° = tan 20° + 2tan 50°`, and see why an attempt through `tan(20° + 30°)` did not match. Angles are in radians (`70° = 7π/18`, `20° = π/9`, `50° = 5π/18`). With `u = 20°`, `tan 70° = cot u` and `tan 50° = cot 2u`, and `cot u = tan u + 2cot 2u` holds because `cos²u − sin²u = cos 2u`.

Source: https://math.stackexchange.com/questions/4143230
-/

namespace OMA.S_mse_4143230

theorem main : Real.tan (7 * Real.pi / 18) = Real.tan (Real.pi / 9) + 2 * Real.tan (5 * Real.pi / 18) := by
  sorry

end OMA.S_mse_4143230
