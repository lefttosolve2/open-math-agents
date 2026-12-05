import Mathlib

/-!
# (cos²x − sin²x)/(1 − tan²x) = cos²x

The question: prove the identity `(cos²x − sin²x)/(1 − tan²x) = cos²x`. Stated where both sides are defined: `cos x ≠ 0` and `tan²x ≠ 1`. Since `1 − tan²x = (cos²x − sin²x)/cos²x`, dividing gives `cos²x`.

Source: https://math.stackexchange.com/questions/704732
-/

namespace OMA.S_mse_704732

theorem main : ∀ x : ℝ, Real.cos x ≠ 0 → Real.tan x ^ 2 ≠ 1 → (Real.cos x ^ 2 - Real.sin x ^ 2) / (1 - Real.tan x ^ 2) = Real.cos x ^ 2 := by
  sorry

end OMA.S_mse_704732
