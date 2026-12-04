import Mathlib

/-!
# x^2+xy+y^2 = 1 and y^2+yz+z^2 = 16 imply xy+yz+zx <= 16/3

The question asks: for real `x, y, z` with `x^2 + xy + y^2 = 1` and `y^2 + yz + z^2 = 16`, prove `xy + yz + zx ≤ 16/3`.

Source: https://math.stackexchange.com/questions/627652
-/

namespace OMA.S_mse_627652

theorem main : ∀ x y z : ℝ, x ^ 2 + x * y + y ^ 2 = 1 → y ^ 2 + y * z + z ^ 2 = 16 → x * y + y * z + z * x ≤ 16 / 3 := by
  sorry

end OMA.S_mse_627652
