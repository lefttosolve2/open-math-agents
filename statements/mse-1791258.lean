import Mathlib

/-!
# sin²10° − sin²20° − sin²40° = −1/2 and cos²10° − cos²20° − cos²40° = −1/2

The question: prove `sin²(10°) − sin²(20°) − sin²(40°) = −1/2` and `cos²(10°) − cos²(20°) − cos²(40°) = −1/2`. Angles in radians (`10° = π/18`). With `sin²y = 1/2 − cos 2y/2` and `cos²y = 1/2 + cos 2y/2`, both reduce to `cos 40° + cos 80° = 2 cos 60° cos 20° = cos 20°`.

Source: https://math.stackexchange.com/questions/1791258
-/

namespace OMA.S_mse_1791258

theorem main : Real.sin (Real.pi / 18) ^ 2 - Real.sin (Real.pi / 9) ^ 2 - Real.sin (2 * Real.pi / 9) ^ 2 = -1 / 2 ∧ Real.cos (Real.pi / 18) ^ 2 - Real.cos (Real.pi / 9) ^ 2 - Real.cos (2 * Real.pi / 9) ^ 2 = -1 / 2 := by
  sorry

end OMA.S_mse_1791258
