import Mathlib

/-!
# If (1+cos A)(1+cos B)(1+cos C) = y = (1−cos A)(1−cos B)(1−cos C), then y = ± sin A sin B sin C

The question: if `(1 + cos A)(1 + cos B)(1 + cos C) = y = (1 − cos A)(1 − cos B)(1 − cos C)`, prove `y = ± sin A sin B sin C`. Multiplying the two expressions gives `y² = (1 − cos²A)(1 − cos²B)(1 − cos²C) = (sin A sin B sin C)²`.

Source: https://math.stackexchange.com/questions/2084182
-/

namespace OMA.S_mse_2084182

theorem main : ∀ A B C y : ℝ, y = (1 + Real.cos A) * (1 + Real.cos B) * (1 + Real.cos C) → y = (1 - Real.cos A) * (1 - Real.cos B) * (1 - Real.cos C) → y = Real.sin A * Real.sin B * Real.sin C ∨ y = -(Real.sin A * Real.sin B * Real.sin C) := by
  sorry

end OMA.S_mse_2084182
