import Mathlib

/-!
# A 3×3 determinant without expanding

The determinant of the matrix with rows `(x² + L, xy, xz)`, `(xy, y² + L, yz)`, `(xz, yz, z² + L)`
equals `L² (x² + y² + z² + L)`.

Source: https://math.stackexchange.com/questions/578322
-/

namespace OMA.S_mse_578322

theorem main : ∀ x y z L : ℝ, Matrix.det !![x ^ 2 + L, x * y, x * z; x * y, y ^ 2 + L, y * z; x * z, y * z, z ^ 2 + L] =
    L ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 + L) := by
  sorry

end OMA.S_mse_578322
