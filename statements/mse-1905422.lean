import Mathlib

/-!
# 1/x < 4 holds exactly when x < 0 or x > 1/4

The question: solving `1/x < 4`, why is the answer `x < 0` or `x > 1/4` rather than just `x > 1/4`? Stated as the solution set over the reals with `x ≠ 0` added (`1/x` is undefined at `0`). For `x < 0`, `1/x < 0 < 4`; for `x > 0`, `1/x < 4` is `1 < 4x`.

Source: https://math.stackexchange.com/questions/1905422
-/

namespace OMA.S_mse_1905422

theorem main : ∀ x : ℝ, x ≠ 0 → (1 / x < 4 ↔ x < 0 ∨ 1 / 4 < x) := by
  sorry

end OMA.S_mse_1905422
