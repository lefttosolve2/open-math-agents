import Mathlib

/-!
# The 4 × 4 determinant with rows (x², (x + 1)², (x + 2)², (x + 3)²) is 0

The question: find, without expanding, the determinant whose rows are `(x², (x + 1)², (x + 2)², (x + 3)²)` for `x = a, b, c, d`. Stated for all real `a, b, c, d`: it is `0`. The columns satisfy `−C₁ + 3C₂ − 3C₃ + C₄ = 0` (a third difference of a quadratic), so the matrix sends the nonzero vector `(−1, 3, −3, 1)` to `0`.

Source: https://math.stackexchange.com/questions/1953843
-/

namespace OMA.S_mse_1953843

theorem main : ∀ a b c d : ℝ, Matrix.det !![a ^ 2, (a + 1) ^ 2, (a + 2) ^ 2, (a + 3) ^ 2; b ^ 2, (b + 1) ^ 2, (b + 2) ^ 2, (b + 3) ^ 2; c ^ 2, (c + 1) ^ 2, (c + 2) ^ 2, (c + 3) ^ 2; d ^ 2, (d + 1) ^ 2, (d + 2) ^ 2, (d + 3) ^ 2] = 0 := by
  sorry

end OMA.S_mse_1953843
