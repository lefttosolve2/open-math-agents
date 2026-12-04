import Mathlib

/-!
# An identity with cotangent and cosecant

The question asks to prove `(csc x - 1) / cot x = cot x / (csc x + 1)`.
Formalized here with `csc x = 1 / sin x` and `cot x = cos x / sin x`, for every real `x` with `sin x ≠ 0` and `cos x ≠ 0` (where both sides are defined).

Source: https://math.stackexchange.com/questions/879195
-/

namespace OMA.S_mse_879195

theorem main : ∀ x : ℝ, Real.sin x ≠ 0 → Real.cos x ≠ 0 → (1 / Real.sin x - 1) / (Real.cos x / Real.sin x) = (Real.cos x / Real.sin x) / (1 / Real.sin x + 1) := by
  sorry

end OMA.S_mse_879195
