import Mathlib

/-!
# cot A/(1 − tan A) + tan A/(1 − cot A) = 1 + tan A + cot A

The question: prove `cot A/(1 − tan A) + tan A/(1 − cot A) = 1 + tan A + cot A`. Both sides are defined when `sin A ≠ 0`, `cos A ≠ 0` and `tan A ≠ 1`, i.e. `sin A ≠ cos A`; these are assumed. With `s = sin A`, `c = cos A` the left side is `c²/(s(c − s)) + s²/(c(s − c)) = (c³ − s³)/(sc(c − s)) = (c² + cs + s²)/(sc)`.

Source: https://math.stackexchange.com/questions/385582
-/

namespace OMA.S_mse_385582

theorem main : ∀ A : ℝ, Real.sin A ≠ 0 → Real.cos A ≠ 0 → Real.sin A ≠ Real.cos A → Real.cot A / (1 - Real.tan A) + Real.tan A / (1 - Real.cot A) = 1 + Real.tan A + Real.cot A := by
  sorry

end OMA.S_mse_385582
