import Mathlib

/-!
# |a + b|^p < 2^p (|a|^p + |b|^p) for real p > 0

The question: for real `a, b` and `p > 0`, show `|a + b|^p < 2^p (|a|^p + |b|^p)`.
Formalized with the hypothesis that `a` and `b` are not both zero, which the strict inequality needs (at `a = b = 0` both sides are `0`).

Source: https://math.stackexchange.com/questions/11122
-/

namespace OMA.S_mse_11122

theorem main : ∀ a b p : ℝ, 0 < p → (a ≠ 0 ∨ b ≠ 0) → |a + b| ^ p < 2 ^ p * (|a| ^ p + |b| ^ p) := by
  sorry

end OMA.S_mse_11122
