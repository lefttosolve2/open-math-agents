import Mathlib

/-!
# Every real number has a real cube root

The question: prove that for any real number `x` there exists a real number `y` with `y³ = x`. For `x ≥ 0` take `y = x^(1/3)`; for `x < 0` take `y = −(−x)^(1/3)`.

Source: https://math.stackexchange.com/questions/651234
-/

namespace OMA.S_mse_651234

theorem main : ∀ x : ℝ, ∃ y : ℝ, y ^ 3 = x := by
  sorry

end OMA.S_mse_651234
