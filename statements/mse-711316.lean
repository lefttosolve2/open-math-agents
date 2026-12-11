import Mathlib

/-!
# Continuous f on [0, 2] with f(0) = f(2) has f(x) = f(y) for some |x − y| = 1

The question: suppose `f` is a continuous function on `[0, 2]` and `f(0) = f(2)`. Prove that there exist `x, y ∈ [0, 2]` with `|x − y| = 1` and `f(x) = f(y)`. Let `g(x) = f(x+1) − f(x)` on `[0, 1]`; then `g(1) = −g(0)`, so `g` has a zero by the intermediate value theorem.

Source: https://math.stackexchange.com/questions/711316
-/

namespace OMA.S_mse_711316

theorem main : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 2) → f 0 = f 2 → ∃ x ∈ Set.Icc (0 : ℝ) 2, ∃ y ∈ Set.Icc (0 : ℝ) 2, |x - y| = 1 ∧ f x = f y := by
  sorry

end OMA.S_mse_711316
