import Mathlib

/-!
# f(x) = f(x + r) for every irrational r forces f to be constant

The question asks: let `f : ℝ → ℝ` satisfy `f(x) = f(x + r)` for every irrational `r` and every real `x`; show that `f` is constant.
Formalized as: under that hypothesis, `f x = f y` for all real `x, y`.

Source: https://math.stackexchange.com/questions/1957219
-/

namespace OMA.S_mse_1957219

theorem main : ∀ f : ℝ → ℝ, (∀ r x : ℝ, Irrational r → f x = f (x + r)) → ∀ x y : ℝ, f x = f y := by
  sorry

end OMA.S_mse_1957219
