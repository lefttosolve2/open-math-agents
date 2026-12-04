import Mathlib

/-!
# 2(a-b) is a period of f

The question asks: if `f` is a function and real constants `a > b` satisfy `f(a+x) = f(a-x)` and `f(b+x) = f(b-x)` for every real `x`, show that `2(a-b)` is a period of `f`.
Formalized here for `f : ℝ → ℝ`, with "period" as `Function.Periodic`.

Source: https://math.stackexchange.com/questions/3538758
-/

namespace OMA.S_mse_3538758

theorem main : ∀ (f : ℝ → ℝ) (a b : ℝ), b < a → (∀ x, f (a + x) = f (a - x)) → (∀ x, f (b + x) = f (b - x)) → Function.Periodic f (2 * (a - b)) := by
  sorry

end OMA.S_mse_3538758
