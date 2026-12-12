import Mathlib

/-!
# No f with 3x^2 + 2x - 1 = |f(x)|

The question asks whether a function `f` with `g(x) = |f(x)|`, where `g(x) = 3x^2 + 2x - 1`, can be found.
Formalized here: there is no `f : ℝ → ℝ` with `3 * x ^ 2 + 2 * x - 1 = |f x|` for all real `x` (at `x = 0` the left side is negative).

Source: https://math.stackexchange.com/questions/2044
-/

namespace OMA.S_mse_2044

theorem main : ¬ ∃ f : ℝ → ℝ, ∀ x : ℝ, 3 * x ^ 2 + 2 * x - 1 = |f x| := by
  sorry

end OMA.S_mse_2044
