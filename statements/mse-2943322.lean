import Mathlib

/-!
# f(a-x) = f(a+x) and f(b-x) = f(b+x) with a > b > 0 make f periodic

The question asks to prove that if `f(a-x) = f(a+x)` and `f(b-x) = f(b+x)` for all `x`, with constants `a > b > 0`, then `f` is periodic.
Formalized here for `f : ℝ → ℝ`: there is a period `T > 0` (namely `2(a-b)`) with `f(x + T) = f(x)` for all `x`.

Source: https://math.stackexchange.com/questions/2943322
-/

namespace OMA.S_mse_2943322

theorem main : ∀ f : ℝ → ℝ, ∀ a b : ℝ, 0 < b → b < a → (∀ x, f (a - x) = f (a + x)) → (∀ x, f (b - x) = f (b + x)) → ∃ T > 0, Function.Periodic f T := by
  sorry

end OMA.S_mse_2943322
