import Mathlib

/-!
# cos²20° + cos²40° + cos²80° = sin²20° + sin²40° + sin²80°

The question: prove `cos²20° + cos²40° + cos²80° = sin²20° + sin²40° + sin²80°`. Angles are in radians, `20° = π/9`. The difference is `cos 40° + cos 80° + cos 160°`; since `cos 40° + cos 80° = 2 cos 60° cos 20° = cos 20°` and `cos 160° = −cos 20°`, it is `0`.

Source: https://math.stackexchange.com/questions/2135044
-/

namespace OMA.S_mse_2135044

theorem main : Real.cos (Real.pi / 9) ^ 2 + Real.cos (2 * Real.pi / 9) ^ 2 + Real.cos (4 * Real.pi / 9) ^ 2 = Real.sin (Real.pi / 9) ^ 2 + Real.sin (2 * Real.pi / 9) ^ 2 + Real.sin (4 * Real.pi / 9) ^ 2 := by
  sorry

end OMA.S_mse_2135044
