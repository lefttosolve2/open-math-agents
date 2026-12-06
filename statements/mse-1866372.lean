import Mathlib

/-!
# If f(a) = f(b) = 0, then αf(x) + f′(x) = 0 for some x ∈ (a, b)

The question: `f` is continuous on `[a, b]`, differentiable on `(a, b)`, and `f(a) = f(b) = 0`; prove that for a real `α` there is `x ∈ (a, b)` with `αf(x) + f′(x) = 0`. Apply Rolle to `g(x) = e^{αx} f(x)`: `g′(x) = e^{αx}(αf(x) + f′(x))`, and `e^{αx} > 0`.

Source: https://math.stackexchange.com/questions/1866372
-/

namespace OMA.S_mse_1866372

theorem main : ∀ (f : ℝ → ℝ) (a b α : ℝ), a < b → ContinuousOn f (Set.Icc a b) → DifferentiableOn ℝ f (Set.Ioo a b) → f a = 0 → f b = 0 → ∃ x ∈ Set.Ioo a b, α * f x + deriv f x = 0 := by
  sorry

end OMA.S_mse_1866372
