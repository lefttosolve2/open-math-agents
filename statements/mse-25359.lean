import Mathlib

/-!
# cos A/(1 − tan A) + sin A/(1 − cot A) = sin A + cos A

The question: prove `cos A/(1 − tan A) + sin A/(1 − cot A) = sin A + cos A`. Both sides are defined when `sin A ≠ 0`, `cos A ≠ 0` and `tan A ≠ 1`, i.e. `sin A ≠ cos A`; these are assumed. The left side is `cos²A/(cos A − sin A) + sin²A/(sin A − cos A) = (cos²A − sin²A)/(cos A − sin A)`.

Source: https://math.stackexchange.com/questions/25359
-/

namespace OMA.S_mse_25359

theorem main : ∀ A : ℝ, Real.sin A ≠ 0 → Real.cos A ≠ 0 → Real.sin A ≠ Real.cos A → Real.cos A / (1 - Real.tan A) + Real.sin A / (1 - Real.cot A) = Real.sin A + Real.cos A := by
  sorry

end OMA.S_mse_25359
