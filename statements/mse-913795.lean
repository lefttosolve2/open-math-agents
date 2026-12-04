import Mathlib

/-!
# x + y ≥ x^α y^(1-α)

The question asks to show `x + y ≥ x^α y^{1-α}` for `α ∈ (0, 1]` and `x, y ∈ [0, ∞)`.
Formalized with real powers (`Real.rpow`) under exactly these hypotheses.

Source: https://math.stackexchange.com/questions/913795
-/

namespace OMA.S_mse_913795

theorem main : ∀ α x y : ℝ, 0 < α → α ≤ 1 → 0 ≤ x → 0 ≤ y → x ^ α * y ^ (1 - α) ≤ x + y := by
  sorry

end OMA.S_mse_913795
