import Mathlib

/-!
# (csc x − sec x)(cot x − tan x) = (csc x + sec x)(sec x csc x − 2)

The question: prove `(csc x − sec x)(cot x − tan x) = (csc x + sec x)(sec x csc x − 2)`. The hypotheses `sin x ≠ 0` and `cos x ≠ 0` (where both sides are defined) are added. With `s = sin x`, `c = cos x`, the difference of the two sides is `(c + s)/(s²c²) · (s² + c² − 1) = 0`.

Source: https://math.stackexchange.com/questions/880899
-/

namespace OMA.S_mse_880899

theorem main : ∀ x : ℝ, Real.sin x ≠ 0 → Real.cos x ≠ 0 → (1 / Real.sin x - 1 / Real.cos x) * (Real.cos x / Real.sin x - Real.sin x / Real.cos x) = (1 / Real.sin x + 1 / Real.cos x) * (1 / Real.cos x * (1 / Real.sin x) - 2) := by
  sorry

end OMA.S_mse_880899
