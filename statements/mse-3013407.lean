import Mathlib

/-!
# log is (1/β)-Lipschitz on [β, ∞)

The question: for `β > 0`, show `|ln x − ln y| ≤ (1/β)|x − y|` for all `x, y ∈ [β, ∞)`. For `x ≥ y`, `ln x − ln y = ln(x/y) ≤ x/y − 1 = (x − y)/y ≤ (x − y)/β`; for `x < y` the left side is negative.

Source: https://math.stackexchange.com/questions/3013407
-/

namespace OMA.S_mse_3013407

theorem main : ∀ β : ℝ, 0 < β → ∀ x y : ℝ, β ≤ x → β ≤ y → |Real.log x - Real.log y| ≤ (1 / β) * |x - y| := by
  sorry

end OMA.S_mse_3013407
