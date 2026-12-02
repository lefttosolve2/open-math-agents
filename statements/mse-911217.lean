import Mathlib

/-!
# Intermediate value theorem: f(0) > 0 and f(1) < 0 give a root

The question asks to prove that if `f(0) > 0` and `f(1) < 0` then some `x₀` has `f(x₀) = 0`.
Formalized here for `f` continuous on `[0, 1]`.

Source: https://math.stackexchange.com/questions/911217
-/

namespace OMA.S_mse_911217

theorem main : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (0 : ℝ) 1) → 0 < f 0 → f 1 < 0 → ∃ x ∈ Set.Icc (0 : ℝ) 1, f x = 0 := by
  sorry

end OMA.S_mse_911217
