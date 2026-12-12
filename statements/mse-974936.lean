import Mathlib

/-!
# A continuous self-map of [0, 1] has a fixed point

The question asks to show that there is `x` in `[0, 1]` with `f(x) = x`.
Formalized here for `f` continuous on `[0, 1]` mapping `[0, 1]` into itself.

Source: https://math.stackexchange.com/questions/974936
-/

namespace OMA.S_mse_974936

theorem main : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (0 : ℝ) 1) → (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1) → ∃ x ∈ Set.Icc (0 : ℝ) 1, f x = x := by
  sorry

end OMA.S_mse_974936
