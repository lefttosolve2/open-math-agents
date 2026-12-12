import Mathlib

/-!
# 4x² + 6x + 3 is a unit in ℤ₈[x]

The question: show that `4x² + 6x + 3` is a unit in `ℤ₈[x]`. Its inverse is `2x + 3`: the product is `8x³ + 24x² + 24x + 9 = 1` in `ℤ₈[x]`.

Source: https://math.stackexchange.com/questions/3172556
-/

namespace OMA.S_mse_3172556

theorem main : IsUnit (4 * Polynomial.X ^ 2 + 6 * Polynomial.X + 3 : Polynomial (ZMod 8)) := by
  sorry

end OMA.S_mse_3172556
