import Mathlib

/-!
# cos 20° cos 30° cos 40° = cos² 10° cos 50°

The question: show `cos(20°)cos(30°)cos(40°) = cos²(10°)cos(50°)` without brute force. Angles in radians (`10° = π/18`). With `cos a cos b = (cos(a + b) + cos(a − b))/2` and `cos 60° = 1/2`, both sides equal `(cos 10° + cos 30° + cos 50°)/4`.

Source: https://math.stackexchange.com/questions/1817746
-/

namespace OMA.S_mse_1817746

theorem main : Real.cos (Real.pi / 9) * Real.cos (Real.pi / 6) * Real.cos (2 * Real.pi / 9) = Real.cos (Real.pi / 18) ^ 2 * Real.cos (5 * Real.pi / 18) := by
  sorry

end OMA.S_mse_1817746
