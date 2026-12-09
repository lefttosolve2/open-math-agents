import Mathlib

/-!
# sin(π/14) + 6 sin²(π/14) − 8 sin⁴(π/14) = 1/2

The question: determine `sin(π/14) + 6 sin²(π/14) − 8 sin⁴(π/14)`. Stated: the value is `1/2`. With `x = π/14`, `sin 4x = cos 3x` because `4x = π/2 − 3x`; expanding and dividing by `cos x > 0` gives `8s³ − 4s² − 4s + 1 = 0` for `s = sin x`, and the expression minus `1/2` is `−(s + 1/2)` times that cubic.

Source: https://math.stackexchange.com/questions/346664
-/

namespace OMA.S_mse_346664

theorem main : Real.sin (Real.pi / 14) + 6 * Real.sin (Real.pi / 14) ^ 2 - 8 * Real.sin (Real.pi / 14) ^ 4 = 1 / 2 := by
  sorry

end OMA.S_mse_346664
