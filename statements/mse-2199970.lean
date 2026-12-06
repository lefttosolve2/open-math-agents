import Mathlib

/-!
# f(x,y) = xy²/(x² + y⁴) is bounded

The question: show that `f(x,y) = xy²/(x² + y⁴)` for `(x,y) ≠ (0,0)`, `f(0,0) = 0`, is bounded. In Lean `0/0 = 0`, so the formula covers `(0,0)` as well. The bound is `|f| ≤ 1/2`, from `2|x|y² ≤ x² + y⁴`, i.e. `(|x| − y²)² ≥ 0`.

Source: https://math.stackexchange.com/questions/2199970
-/

namespace OMA.S_mse_2199970

theorem main : ∀ x y : ℝ, |x * y ^ 2 / (x ^ 2 + y ^ 4)| ≤ 1 / 2 := by
  sorry

end OMA.S_mse_2199970
