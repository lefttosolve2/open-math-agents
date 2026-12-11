import Mathlib

/-!
# No strictly increasing function ℚ → ℝ is onto ℝ

The question: show that there is no strictly increasing function `f : ℚ → ℝ` with `f(ℚ) = ℝ`. The image of a countable set is countable and `ℝ` is not, so no map `ℚ → ℝ` is onto, increasing or not.

Source: https://math.stackexchange.com/questions/1904065
-/

namespace OMA.S_mse_1904065

theorem main : ¬ ∃ f : ℚ → ℝ, StrictMono f ∧ Function.Surjective f := by
  sorry

end OMA.S_mse_1904065
