import Mathlib

/-!
# cos²20° − cos 20° sin 10° + sin²10° = 3/4

The question: show that `cos²20° − cos 20° sin 10° + sin²10° = 3/4`. Angles are in radians: `20° = π/9`, `10° = π/18`. With `s = sin 10°`, `cos 20° = 1 − 2s²`, and `sin 30° = 3s − 4s³ = 1/2`; the left side minus `3/4` equals `(s + 1/2)(4s³ − 3s + 1/2) = 0`.

Source: https://math.stackexchange.com/questions/3117979
-/

namespace OMA.S_mse_3117979

theorem main : Real.cos (Real.pi / 9) ^ 2 - Real.cos (Real.pi / 9) * Real.sin (Real.pi / 18) + Real.sin (Real.pi / 18) ^ 2 = 3 / 4 := by
  sorry

end OMA.S_mse_3117979
