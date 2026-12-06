import Mathlib

/-!
# If |f'| ≤ r < 1, then f has at most one fixed point

The question: given `|f'(x)| ≤ r < 1` for all `x`, show that `f(x) = x` has a unique solution. Stated as uniqueness for differentiable `f : ℝ → ℝ`. If `f(a) = a` and `f(b) = b` with `a ≠ b`, the mean value theorem gives `c` with `f'(c) = (f(b) − f(a))/(b − a) = 1`, contradicting `|f'(c)| ≤ r < 1`.

Source: https://math.stackexchange.com/questions/1073613
-/

namespace OMA.S_mse_1073613

theorem main : ∀ (f : ℝ → ℝ) (r : ℝ), r < 1 → Differentiable ℝ f → (∀ x, |deriv f x| ≤ r) → ∀ a b, f a = a → f b = b → a = b := by
  sorry

end OMA.S_mse_1073613
