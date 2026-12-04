import Mathlib

/-!
# sin 105° = √(2 + √3)/2, not √(2 + √3)/4

The question asks whether `sin 105° = √(2 + √3)/4` is correct.
Formalized here over `ℝ` with `105° = 105π/180`: the exact value is `√(2 + √3)/2`, so the proposed value is wrong.

Source: https://math.stackexchange.com/questions/872114
-/

namespace OMA.S_mse_872114

theorem main : Real.sin (105 / 180 * Real.pi) = Real.sqrt (2 + Real.sqrt 3) / 2 ∧ Real.sin (105 / 180 * Real.pi) ≠ Real.sqrt (2 + Real.sqrt 3) / 4 := by
  sorry

end OMA.S_mse_872114
