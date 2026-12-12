import Mathlib

/-!
# x|x| is differentiable everywhere, with derivative 2|x|

The question: prove that `x|x|` is differentiable at every point. The statement gives the derivative `2|x|`. Near `x > 0` the function is `x²`, near `x < 0` it is `−x²`, and at `0` the difference quotient is `|h| → 0`.

Source: https://math.stackexchange.com/questions/2864862
-/

namespace OMA.S_mse_2864862

theorem main : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x * |x|) (2 * |x|) x := by
  sorry

end OMA.S_mse_2864862
