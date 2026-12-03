import Mathlib

/-!
# sqrt(x-1) + sqrt(y-1) ≤ xy for x, y ≥ 1

The question asks for a proof of `√(x-1) + √(y-1) ≤ xy` for `x, y ≥ 1`.
Formalized here: as stated.

Source: https://math.stackexchange.com/questions/4455028
-/

namespace OMA.S_mse_4455028

theorem main : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → Real.sqrt (x - 1) + Real.sqrt (y - 1) ≤ x * y := by
  sorry

end OMA.S_mse_4455028
