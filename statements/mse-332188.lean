import Mathlib

/-!
# x/(xy+x+1) + y/(yz+y+1) + z/(zx+z+1) = 1 when xyz = 1

The question asks to prove `x/(xy+x+1) + y/(yz+y+1) + z/(zx+z+1) = 1` given `xyz = 1`.
Formalized here for real `x, y, z` with `xyz = 1` and all three denominators nonzero (the hypothesis that the fractions are defined).

Source: https://math.stackexchange.com/questions/332188
-/

namespace OMA.S_mse_332188

theorem main : ∀ x y z : ℝ, x * y * z = 1 → x * y + x + 1 ≠ 0 → y * z + y + 1 ≠ 0 → z * x + z + 1 ≠ 0 → x / (x * y + x + 1) + y / (y * z + y + 1) + z / (z * x + z + 1) = 1 := by
  sorry

end OMA.S_mse_332188
