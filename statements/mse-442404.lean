import Mathlib

/-!
# The equation x sin x = 2 has a real solution

The question: a Heron-formula argument seems to show `x sin x = 2` has no real solution, yet it has one; what is wrong? The statement here is the fact the argument contradicts: a real solution exists. `x sin x` is `0` at `2π` and `5π/2 > 2` at `5π/2`, so the intermediate value theorem gives a solution between them.

Source: https://math.stackexchange.com/questions/442404
-/

namespace OMA.S_mse_442404

theorem main : ∃ x : ℝ, x * Real.sin x = 2 := by
  sorry

end OMA.S_mse_442404
