import Mathlib

/-!
# If arcsin x + arcsin y = π/2, then x² + y² = 1

The question: if `arcsin x + arcsin y = π/2`, prove `x² + y² = 1`. Stated for `x, y ∈ [−1, 1]` (the domain of `arcsin`; Mathlib extends `arcsin` by clamping, where the claim fails). Then `y = sin(arcsin y) = sin(π/2 − arcsin x) = cos(arcsin x) = √(1 − x²)`.

Source: https://math.stackexchange.com/questions/1388863
-/

namespace OMA.S_mse_1388863

theorem main : ∀ x y : ℝ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 → Real.arcsin x + Real.arcsin y = Real.pi / 2 → x ^ 2 + y ^ 2 = 1 := by
  sorry

end OMA.S_mse_1388863
