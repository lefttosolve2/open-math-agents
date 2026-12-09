import Mathlib

/-!
# tan 40° + √3 = 4 sin 40°

The question: prove `tan 40° + √3 = 4 sin 40°`. Stated in radians (`40° = 2π/9`). With `t = 2π/9`, `cos t > 0`; multiplying by `cos t` the claim is `sin t + √3 cos t = 4 sin t cos t`. The left side is `2 sin(t + π/3)`, and `t + π/3 = π − 2t`, so `sin(t + π/3) = sin 2t = 2 sin t cos t`.

Source: https://math.stackexchange.com/questions/1370329
-/

namespace OMA.S_mse_1370329

theorem main : Real.tan (2 * Real.pi / 9) + Real.sqrt 3 = 4 * Real.sin (2 * Real.pi / 9) := by
  sorry

end OMA.S_mse_1370329
