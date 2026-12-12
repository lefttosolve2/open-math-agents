import Mathlib

/-!
# (x−y)(y−z)(z−x) = x+y+z forces 27 | x+y+z

The question asks: for integers `x, y, z` with `(x−y)(y−z)(z−x) = x+y+z`, prove that `27 ∣ x+y+z`.
Formalized here over the integers as stated.

Source: https://math.stackexchange.com/questions/588096
-/

namespace OMA.S_mse_588096

theorem main : ∀ x y z : ℤ, (x - y) * (y - z) * (z - x) = x + y + z → 27 ∣ x + y + z := by
  sorry

end OMA.S_mse_588096
