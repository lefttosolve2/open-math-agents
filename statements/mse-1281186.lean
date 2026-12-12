import Mathlib

/-!
# cos x/(1 − sin x) − tan x = sec x

The question: prove `cos x/(1 − sin x) − tan x = sec x`. Both sides need `cos x ≠ 0`, and the left side `sin x ≠ 1`; these are assumed, and `sec x` is written `1 / cos x`. Over the common denominator the numerator is `cos²x − sin x + sin²x = 1 − sin x`.

Source: https://math.stackexchange.com/questions/1281186
-/

namespace OMA.S_mse_1281186

theorem main : ∀ x : ℝ, Real.cos x ≠ 0 → Real.sin x ≠ 1 → Real.cos x / (1 - Real.sin x) - Real.tan x = 1 / Real.cos x := by
  sorry

end OMA.S_mse_1281186
