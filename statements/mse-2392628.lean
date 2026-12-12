import Mathlib

/-!
# All functions with x + f(1/x) = 2 f(x)

The question asks for all functions with `x + f(1/x) = 2 f(x)`.
Formalized here: for `f : ℝ → ℝ`, the equation holds for all `x ≠ 0` iff `f x = (2x + 1/x)/3` for all `x ≠ 0`.

Source: https://math.stackexchange.com/questions/2392628
-/

namespace OMA.S_mse_2392628

theorem main : ∀ f : ℝ → ℝ, (∀ x : ℝ, x ≠ 0 → x + f (1 / x) = 2 * f x) ↔ (∀ x : ℝ, x ≠ 0 → f x = (2 * x + 1 / x) / 3) := by
  sorry

end OMA.S_mse_2392628
