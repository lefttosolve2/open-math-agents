import Mathlib

/-!
# ½√(4 sin² 36° − 1) = cos 72°

The question: prove that `½√(4 sin²(36°) − 1) = cos(72°)`. Stated in radians: `36° = π/5`, `72° = 2π/5`. With `cos(π/5) = (1 + √5)/4`: `4 sin²(π/5) − 1 = ((√5 − 1)/2)²`, and `cos(2π/5) = 2cos²(π/5) − 1 = (√5 − 1)/4`.

Source: https://math.stackexchange.com/questions/1600101
-/

namespace OMA.S_mse_1600101

theorem main : (1 / 2 : ℝ) * Real.sqrt (4 * Real.sin (Real.pi / 5) ^ 2 - 1) = Real.cos (2 * Real.pi / 5) := by
  sorry

end OMA.S_mse_1600101
