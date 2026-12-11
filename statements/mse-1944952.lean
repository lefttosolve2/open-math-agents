import Mathlib

/-!
# Finding the missing entry x from a determinant equal to (a-1)^3

The question gives `det [[a² + 2a, 2a + 1, 1], [2a + 1, x, 1], [3, 3, 1]] = (a - 1)³` and asks to prove `x = a + 2`.
Formalized here over the reals; the determinant is `(a + 3)(a - 1) x + (terms without x)`, so `a ≠ 1` and `a ≠ -3` are needed for `x` to be determined.

Source: https://math.stackexchange.com/questions/1944952
-/

namespace OMA.S_mse_1944952

theorem main : ∀ a x : ℝ, a ≠ 1 → a ≠ -3 → Matrix.det !![a ^ 2 + 2 * a, 2 * a + 1, 1; 2 * a + 1, x, 1; 3, 3, 1] = (a - 1) ^ 3 → x = a + 2 := by
  sorry

end OMA.S_mse_1944952
