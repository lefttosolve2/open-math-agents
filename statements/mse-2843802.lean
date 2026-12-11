import Mathlib

/-!
# The solution set of |2x - 3| > -|x + 3| is all of ℝ

The question: solve `|2x - 3| > -|x + 3|` over the reals. Answer: every real `x` is a solution.

Source: https://math.stackexchange.com/questions/2843802
-/

namespace OMA.S_mse_2843802

theorem main : {x : ℝ | |2 * x - 3| > -|x + 3|} = Set.univ := by
  sorry

end OMA.S_mse_2843802
