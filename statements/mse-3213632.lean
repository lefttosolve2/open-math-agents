import Mathlib

/-!
# There is a unique ring homomorphism ℤ[i] → ℤ/2ℤ

The question: prove that there is a unique homomorphism from `ℤ[i]` to `ℤ/2ℤ` (ring homomorphisms sending `1` to `1`, as the asker clarifies). Existence: `i ↦ 1` works because `1 · 1 = −1` in `ℤ/2ℤ`. Uniqueness: a homomorphism is fixed by the image `s` of `i`, and `s² = −1 = 1` forces `s = 1`.

Source: https://math.stackexchange.com/questions/3213632
-/

namespace OMA.S_mse_3213632

theorem main : Nonempty (GaussianInt →+* ZMod 2) ∧ ∀ f g : GaussianInt →+* ZMod 2, f = g := by
  sorry

end OMA.S_mse_3213632
