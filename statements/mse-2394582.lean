import Mathlib

/-!
# ln(x + sqrt(x^2+1)) is an odd function

The question asks to show that `f(x) = ln(x + √(x^2+1))` is an odd function.
Formalized here as `f(-x) = -f(x)` for every real `x`.

Source: https://math.stackexchange.com/questions/2394582
-/

namespace OMA.S_mse_2394582

theorem main : ∀ x : ℝ, Real.log (-x + √((-x) ^ 2 + 1)) = -Real.log (x + √(x ^ 2 + 1)) := by
  sorry

end OMA.S_mse_2394582
