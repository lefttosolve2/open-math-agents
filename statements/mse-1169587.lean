import Mathlib

/-!
# x/(x + 1) is uniformly continuous on [0, ∞)

The question: show that `f(x) = x/(x + 1)` is uniformly continuous on `[0, ∞)`. Stated in ε-δ form. For `x, y ≥ 0`, `|f(x) − f(y)| = |x − y|/((x + 1)(y + 1)) ≤ |x − y|`, so `δ = ε` works.

Source: https://math.stackexchange.com/questions/1169587
-/

namespace OMA.S_mse_1169587

theorem main : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |x - y| < δ → |x / (x + 1) - y / (y + 1)| < ε := by
  sorry

end OMA.S_mse_1169587
