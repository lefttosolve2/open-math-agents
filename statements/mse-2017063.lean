import Mathlib

/-!
# xyz >= xy + yz + zx implies sqrt(xyz) >= sqrt x + sqrt y + sqrt z

The question asks to prove that for positive `x, y, z` with `xyz ≥ xy + yz + xz`, `√(xyz) ≥ √x + √y + √z`.
Formalized here over `ℝ` exactly so.

Source: https://math.stackexchange.com/questions/2017063
-/

namespace OMA.S_mse_2017063

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x * y + y * z + x * z ≤ x * y * z → Real.sqrt x + Real.sqrt y + Real.sqrt z ≤ Real.sqrt (x * y * z) := by
  sorry

end OMA.S_mse_2017063
