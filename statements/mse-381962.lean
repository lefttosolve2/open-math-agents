import Mathlib

/-!
# 2 = 2 cos x + x sin x has no solution in (0, 2π)

The question: show that the equation `2 = 2 cos x + x sin x` has no solution in `(0, 2π)`. With `x = 2t` the equation becomes `sin t = t cos t` (since `sin t > 0`), which fails on `(0, π/2)` because `t < tan t`, and on `[π/2, π)` because `cos t ≤ 0`.

Source: https://math.stackexchange.com/questions/381962
-/

namespace OMA.S_mse_381962

theorem main : ∀ x : ℝ, 0 < x → x < 2 * Real.pi → 2 * Real.cos x + x * Real.sin x ≠ 2 := by
  sorry

end OMA.S_mse_381962
