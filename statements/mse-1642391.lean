import Mathlib

/-!
# If 8x - 10y + 27z = 0 then 60 divides (2x - y)(2y - z)(3z + 2x)

The question asks: given integers `x, y, z` with `8x - 10y + 27z = 0`, prove that `(2x - y)(2y - z)(3z + 2x)` is divisible by `60`.

Source: https://math.stackexchange.com/questions/1642391
-/

namespace OMA.S_mse_1642391

theorem main : ∀ x y z : ℤ, 8 * x - 10 * y + 27 * z = 0 → (60 : ℤ) ∣ (2 * x - y) * (2 * y - z) * (3 * z + 2 * x) := by
  sorry

end OMA.S_mse_1642391
