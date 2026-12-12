import Mathlib

/-!
# (x+y)(y+z)(x+z) ≤ 8/27 (x+y+z)^3

The question asks to prove `(x+y)(y+z)(x+z) ≤ (8/27)(x+y+z)^3` for `x, y, z > 0`.
Formalized here over the reals.

Source: https://math.stackexchange.com/questions/1950636
-/

namespace OMA.S_mse_1950636

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → (x + y) * (y + z) * (x + z) ≤ 8 / 27 * (x + y + z) ^ 3 := by
  sorry

end OMA.S_mse_1950636
