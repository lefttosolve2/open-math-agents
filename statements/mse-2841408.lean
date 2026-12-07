import Mathlib

/-!
# If f′(x) = sin(x² + f(x)²), then |f(2x) − f(x)| ≤ |x|

The question: suppose `f` is defined on `ℝ` and `f′(x) = sin(x² + f(x)²)` for all `x`; prove that `|f(2x) − f(x)| ≤ |x|` for all real `x`. Since `|f′| ≤ 1`, the mean value inequality gives `|f(2x) − f(x)| ≤ |2x − x| = |x|`.

Source: https://math.stackexchange.com/questions/2841408
-/

namespace OMA.S_mse_2841408

theorem main : ∀ f : ℝ → ℝ, (∀ x, HasDerivAt f (Real.sin (x ^ 2 + f x ^ 2)) x) → ∀ x, |f (2 * x) - f x| ≤ |x| := by
  sorry

end OMA.S_mse_2841408
