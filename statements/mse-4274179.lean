import Mathlib

/-!
# (I − xyᵀ)⁻¹ = I − xyᵀ/(xᵀy − 1) when xᵀy ≠ 1

The question: for `x, y ∈ ℝⁿ` with `xᵀy ≠ 1`, show `(I − xyᵀ)⁻¹ = I − xyᵀ/(xᵀy − 1)`. With `V = xyᵀ`, `V² = (xᵀy)V`, so `(I − V)(I − tV) = I + (t(xᵀy − 1) − 1)V = I` for `t = 1/(xᵀy − 1)`.

Source: https://math.stackexchange.com/questions/4274179
-/

namespace OMA.S_mse_4274179

theorem main : ∀ (n : ℕ) (x y : Fin n → ℝ), dotProduct x y ≠ 1 → (1 - Matrix.vecMulVec x y)⁻¹ = 1 - (1 / (dotProduct x y - 1)) • Matrix.vecMulVec x y := by
  sorry

end OMA.S_mse_4274179
