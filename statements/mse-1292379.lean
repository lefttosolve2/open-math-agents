import Mathlib

/-!
# 1/(sin x + 1) - 1/(sin x - 1) = 2 sec^2 x

The question asks to prove `1/(sin x + 1) - 1/(sin x - 1) = 2 sec^2 x`.
Formalized here for real `x` with `cos x ≠ 0` (where `sec x = 1/cos x` is defined), writing `2 sec^2 x` as `2 / cos^2 x`.

Source: https://math.stackexchange.com/questions/1292379
-/

namespace OMA.S_mse_1292379

theorem main : ∀ x : ℝ, Real.cos x ≠ 0 → 1 / (Real.sin x + 1) - 1 / (Real.sin x - 1) = 2 / Real.cos x ^ 2 := by
  sorry

end OMA.S_mse_1292379
