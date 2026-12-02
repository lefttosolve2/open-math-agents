import Mathlib

/-!
# A real quadratic has at most two roots

The question asks how to prove that a quadratic equation has at most two roots.
Formalized here: for `a ≠ 0` there are no three pairwise distinct real roots of `a x² + b x + c`.

Source: https://math.stackexchange.com/questions/1688685
-/

namespace OMA.S_mse_1688685

theorem main : ∀ a b c x y z : ℝ, a ≠ 0 → x ≠ y → x ≠ z → y ≠ z → a * x ^ 2 + b * x + c = 0 → a * y ^ 2 + b * y + c = 0 → a * z ^ 2 + b * z + c = 0 → False := by
  sorry

end OMA.S_mse_1688685
