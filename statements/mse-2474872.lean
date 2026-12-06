import Mathlib

/-!
# (2 − csc²A)/(csc²A + 2 cot A) = (sin A − cos A)/(sin A + cos A)

The question: show `(2 − csc²A)/(csc²A + 2 cot A) = (sin A − cos A)/(sin A + cos A)`. Written with `csc A = 1/sin A` and `cot A = cos A/sin A`, under the hypotheses `sin A ≠ 0` and `sin A + cos A ≠ 0`, the points where the right side is defined. With `sin²A + cos²A = 1` both sides reduce to the same quotient.

Source: https://math.stackexchange.com/questions/2474872
-/

namespace OMA.S_mse_2474872

theorem main : ∀ A : ℝ, Real.sin A ≠ 0 → Real.sin A + Real.cos A ≠ 0 → (2 - (1 / Real.sin A) ^ 2) / ((1 / Real.sin A) ^ 2 + 2 * (Real.cos A / Real.sin A)) = (Real.sin A - Real.cos A) / (Real.sin A + Real.cos A) := by
  sorry

end OMA.S_mse_2474872
