import Mathlib

/-!
# xy + yz + zx ≥ x√(yz) + y√(xz) + z√(xy)

The question asks to prove that `xy + yz + zx ≥ x√(yz) + y√(xz) + z√(xy)` if `x, y, z > 0`.

Source: https://math.stackexchange.com/questions/3803069
-/

namespace OMA.S_mse_3803069

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x * y + y * z + z * x ≥ x * Real.sqrt (y * z) + y * Real.sqrt (x * z) + z * Real.sqrt (x * y) := by
  sorry

end OMA.S_mse_3803069
