import Mathlib

/-!
# (1 − √x)/(1 + √x) is injective for x > 0

The question: show that `(1 − √x)/(1 + √x)` is injective for `x > 0`. Clearing denominators in `f(x) = f(y)` gives `2√y = 2√x`, so `x = y`.

Source: https://math.stackexchange.com/questions/494846
-/

namespace OMA.S_mse_494846

theorem main : ∀ x y : ℝ, 0 < x → 0 < y → (1 - Real.sqrt x) / (1 + Real.sqrt x) = (1 - Real.sqrt y) / (1 + Real.sqrt y) → x = y := by
  sorry

end OMA.S_mse_494846
