import Mathlib

/-!
# If x, y, z ∈ [2, 7] and x + y + z = 12 then x³ + y³ + z³ ≤ 316 + x² + y² + z²

The question asks: for every `x, y, z ∈ [2, 7]` with `x + y + z = 12`, prove that `x³ + y³ + z³ ≤ 316 + x² + y² + z²`.
Formalized here for real `x`, `y`, `z`.

Source: https://math.stackexchange.com/questions/4119427
-/

namespace OMA.S_mse_4119427

theorem main : ∀ x y z : ℝ, 2 ≤ x → x ≤ 7 → 2 ≤ y → y ≤ 7 → 2 ≤ z → z ≤ 7 → x + y + z = 12 → x ^ 3 + y ^ 3 + z ^ 3 ≤ 316 + x ^ 2 + y ^ 2 + z ^ 2 := by
  sorry

end OMA.S_mse_4119427
