import Mathlib

/-!
# ℤ₂ × ℤ₁₆ is not isomorphic to ℤ₄ × ℤ₈

The question: how can one prove that `ℤ₂ × ℤ₁₆` is not isomorphic to `ℤ₄ × ℤ₈`? As additive groups. Every element of `ℤ₄ × ℤ₈` is killed by `8`, but `8·(0, 1) = (0, 8) ≠ 0` in `ℤ₂ × ℤ₁₆`, and an isomorphism would transport this.

Source: https://math.stackexchange.com/questions/3371770
-/

namespace OMA.S_mse_3371770

theorem main : ¬ Nonempty (ZMod 2 × ZMod 16 ≃+ ZMod 4 × ZMod 8) := by
  sorry

end OMA.S_mse_3371770
