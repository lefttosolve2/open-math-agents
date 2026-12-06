import Mathlib

/-!
# ℚ × ℤ₂ is not isomorphic to ℚ

The question: prove that the additive group `ℚ × ℤ₂` is not isomorphic to `ℚ`. The element `(0, 1)` has order `2`: if `e` were an isomorphism, `2·e(0, 1) = e((0, 1) + (0, 1)) = e(0) = 0`, so `e(0, 1) = 0` in `ℚ` and `(0, 1) = 0`, which is false.

Source: https://math.stackexchange.com/questions/1178895
-/

namespace OMA.S_mse_1178895

theorem main : ¬ Nonempty (ℚ × ZMod 2 ≃+ ℚ) := by
  sorry

end OMA.S_mse_1178895
