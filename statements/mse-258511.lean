import Mathlib

/-!
# Every convex function ℝ → ℝ is continuous

The question asks to prove that every convex function is continuous.
Formalized here for a function `ℝ → ℝ` convex on all of `ℝ`.

Source: https://math.stackexchange.com/questions/258511
-/

namespace OMA.S_mse_258511

theorem main : ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → Continuous f := by
  sorry

end OMA.S_mse_258511
