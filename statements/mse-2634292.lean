import Mathlib

/-!
# arcsin x + arcsin y + arcsin z = π/2 implies x² + y² + z² + 2xyz = 1

The question: if `sin⁻¹ x + sin⁻¹ y + sin⁻¹ z = π/2`, prove `x² + y² + z² + 2xyz = 1`. The hypotheses `x, y, z ∈ [−1, 1]` are added: they are the domain of `sin⁻¹`, implicit in the question. Then `z = sin(π/2 − arcsin x − arcsin y) = √(1−x²)√(1−y²) − xy`, and squaring `z + xy` gives the identity.

Source: https://math.stackexchange.com/questions/2634292
-/

namespace OMA.S_mse_2634292

theorem main : ∀ x y z : ℝ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 → -1 ≤ z → z ≤ 1 → Real.arcsin x + Real.arcsin y + Real.arcsin z = Real.pi / 2 → x ^ 2 + y ^ 2 + z ^ 2 + 2 * x * y * z = 1 := by
  sorry

end OMA.S_mse_2634292
