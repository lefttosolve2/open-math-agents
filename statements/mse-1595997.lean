import Mathlib

/-!
# f(x,y) = (y/(1+x+y), x/(1+x+y)) on x + y ≠ -1 is not onto ℝ²

The question: with `A = {(x, y) ∈ ℝ² : x + y ≠ -1}` and `f(x, y) = (y/(1+x+y), x/(1+x+y))`, is `f(A) = ℝ²`? Answer: no; for example `(1, 0)` is not in the image (the coordinates of any image point sum to `1 - 1/(1+x+y) ≠ 1`).

Source: https://math.stackexchange.com/questions/1595997
-/

namespace OMA.S_mse_1595997

theorem main : ¬ ∀ p : ℝ × ℝ, ∃ x y : ℝ, x + y ≠ -1 ∧ (y / (1 + x + y), x / (1 + x + y)) = p := by
  sorry

end OMA.S_mse_1595997
