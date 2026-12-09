import Mathlib

/-!
# ℚ/ℤ is not isomorphic to ℚ

The question: is `ℚ/ℤ` isomorphic to `ℚ` (as groups)? No. Stated with `ℤ` as the subgroup of integer multiples of `1` in `ℚ`: there is no additive isomorphism `ℚ/ℤ ≃+ ℚ`. The class of `1/2` is nonzero with `2·(1/2) = 0` in `ℚ/ℤ`, while `ℚ` has no nonzero element of finite order.

Source: https://math.stackexchange.com/questions/364224
-/

namespace OMA.S_mse_364224

theorem main : IsEmpty ((ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ≃+ ℚ) := by
  sorry

end OMA.S_mse_364224
