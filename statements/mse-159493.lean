import Mathlib

/-!
# The only function ℝ → ℝ that is both even and odd is 0

The question: can a function be even and odd at the same time? Stated for `f : ℝ → ℝ`: `f` is both even and odd exactly when `f = 0`. If `f(−x) = f(x)` and `f(−x) = −f(x)`, then `f(x) = −f(x)`.

Source: https://math.stackexchange.com/questions/159493
-/

namespace OMA.S_mse_159493

theorem main : ∀ f : ℝ → ℝ, ((∀ x, f (-x) = f x) ∧ (∀ x, f (-x) = -f x)) ↔ f = 0 := by
  sorry

end OMA.S_mse_159493
