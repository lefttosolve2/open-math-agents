import Mathlib

/-!
# x + y + z = 0 gives x(1/y+1/z) + y(1/z+1/x) + z(1/x+1/y) = -3

The question asks for the value of `x(1/y + 1/z) + y(1/z + 1/x) + z(1/x + 1/y)` when `x + y + z = 0`.
Formalized here: for nonzero reals `x, y, z` with `x + y + z = 0`, the value is `−3`.

Source: https://math.stackexchange.com/questions/2039
-/

namespace OMA.S_mse_2039

theorem main : ∀ x y z : ℝ, x ≠ 0 → y ≠ 0 → z ≠ 0 → x + y + z = 0 →
    x * (1 / y + 1 / z) + y * (1 / z + 1 / x) + z * (1 / x + 1 / y) = -3 := by
  sorry

end OMA.S_mse_2039
