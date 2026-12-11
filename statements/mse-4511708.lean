import Mathlib

/-!
# f(1) = c and f(x+1) = f(x) + f(1) do not force additivity

The question asks whether `f(1) = c` and `f(x+1) = f(x) + f(1)` imply `f(x+y) = f(x) + f(y)`.
Formalized here as the negation for functions `ℝ → ℝ` (it fails for `f x = x + sin (2πx)`).

Source: https://math.stackexchange.com/questions/4511708
-/

namespace OMA.S_mse_4511708

theorem main : ¬ ∀ f : ℝ → ℝ, (∀ x, f (x + 1) = f x + f 1) → ∀ x y, f (x + y) = f x + f y := by
  sorry

end OMA.S_mse_4511708
