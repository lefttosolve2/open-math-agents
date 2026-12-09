import Mathlib

/-!
# 3 sin⁴x − 2 sin⁶x = 1 − 3 cos⁴x + 2 cos⁶x

The question: prove the identity `3 sin⁴ x − 2 sin⁶ x = 1 − 3 cos⁴ x + 2 cos⁶ x`. Substituting `sin² x = 1 − cos² x` makes both sides the same polynomial in `cos² x`.

Source: https://math.stackexchange.com/questions/508763
-/

namespace OMA.S_mse_508763

theorem main : ∀ x : ℝ, 3 * Real.sin x ^ 4 - 2 * Real.sin x ^ 6 = 1 - 3 * Real.cos x ^ 4 + 2 * Real.cos x ^ 6 := by
  sorry

end OMA.S_mse_508763
