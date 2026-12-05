import Mathlib

/-!
# xy + yz + zx + 2xyz = 1 ⟹ 4x + y + z ≥ 2

The question: let `x, y, z > 0` satisfy `xy + yz + zx + 2xyz = 1`. Prove that `4x + y + z ≥ 2`.

Source: https://math.stackexchange.com/questions/1336026
-/

namespace OMA.S_mse_1336026

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x * y + y * z + z * x + 2 * x * y * z = 1 → 4 * x + y + z ≥ 2 := by
  sorry

end OMA.S_mse_1336026
