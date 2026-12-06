import Mathlib

/-!
# A positive continuous function on [a, b] is bounded below by some c > 0

The question: if `f : [a, b] → ℝ` is continuous with `f(x) > 0` for all `x`, prove that there is `c > 0` with `f(x) > c` for all `x`. `[a, b]` is compact, so `f` attains a minimum `f(x₀) > 0`, and `c = f(x₀)/2` works. If `[a, b]` is empty, any `c` works.

Source: https://math.stackexchange.com/questions/2692266
-/

namespace OMA.S_mse_2692266

theorem main : ∀ (a b : ℝ) (f : ℝ → ℝ), ContinuousOn f (Set.Icc a b) → (∀ x ∈ Set.Icc a b, 0 < f x) → ∃ c > 0, ∀ x ∈ Set.Icc a b, c < f x := by
  sorry

end OMA.S_mse_2692266
