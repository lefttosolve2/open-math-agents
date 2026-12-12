import Mathlib

/-!
# 2 cos x / (cos 2x + 1) = sec x

The question asks to prove `2 cos x / (cos 2x + 1) = sec x`.
Formalized here for real `x` with `cos x ≠ 0` (where `sec x` is defined), writing `sec x` as `1 / cos x`.

Source: https://math.stackexchange.com/questions/1787867
-/

namespace OMA.S_mse_1787867

theorem main : ∀ x : ℝ, Real.cos x ≠ 0 → 2 * Real.cos x / (Real.cos (2 * x) + 1) = 1 / Real.cos x := by
  sorry

end OMA.S_mse_1787867
