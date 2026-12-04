import Mathlib

/-!
# f(x) = 5x^2/(1 + x^2) is bounded

The question asks to show that `f(x) = 5x^2/(1+x^2)` is a bounded function.
Formalized here as: some `M` bounds `|f(x)|` for every real `x`.

Source: https://math.stackexchange.com/questions/1635471
-/

namespace OMA.S_mse_1635471

theorem main : ∃ M : ℝ, ∀ x : ℝ, |5 * x ^ 2 / (1 + x ^ 2)| ≤ M := by
  sorry

end OMA.S_mse_1635471
