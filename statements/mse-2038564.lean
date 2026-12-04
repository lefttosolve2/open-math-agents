import Mathlib

/-!
# In x^2 + y^2 = z^2, one of x and y is a multiple of 3

The question asks to show that if `x^2 + y^2 = z^2` (integers), then at least one of `x` and `y` is a multiple of `3`.

Source: https://math.stackexchange.com/questions/2038564
-/

namespace OMA.S_mse_2038564

theorem main : ∀ x y z : ℤ, x ^ 2 + y ^ 2 = z ^ 2 → (3 : ℤ) ∣ x ∨ (3 : ℤ) ∣ y := by
  sorry

end OMA.S_mse_2038564
