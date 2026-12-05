import Mathlib

/-!
# (x-1)(y-1)(z-1) ≥ 8 when 1/x + 1/y + 1/z = 1

The question asks for a proof that if `1/x + 1/y + 1/z = 1` with `x, y, z` positive reals, then `(x-1)(y-1)(z-1) ≥ 8`.
Formalized here: for real `x y z > 0` with `1/x + 1/y + 1/z = 1`, `8 ≤ (x - 1) * (y - 1) * (z - 1)`.

Source: https://math.stackexchange.com/questions/1714212
-/

namespace OMA.S_mse_1714212

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → 1 / x + 1 / y + 1 / z = 1 → 8 ≤ (x - 1) * (y - 1) * (z - 1) := by
  sorry

end OMA.S_mse_1714212
