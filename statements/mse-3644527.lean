import Mathlib

/-!
# f(x) ≤ x and f(x+y) ≤ f(x) + f(y) force f(x) = x

The question asks what follows from `f(x) ≤ x` and `f(x+y) ≤ f(x) + f(y)`; the answer is `f(x) = x`.
Formalized here: for `f : ℝ → ℝ`.

Source: https://math.stackexchange.com/questions/3644527
-/

namespace OMA.S_mse_3644527

theorem main : ∀ f : ℝ → ℝ, (∀ x, f x ≤ x) → (∀ x y, f (x + y) ≤ f x + f y) → ∀ x, f x = x := by
  sorry

end OMA.S_mse_3644527
