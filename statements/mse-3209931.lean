import Mathlib

/-!
# If g f′ = f g′ and g never vanishes, then f = c g

The question (Fitzpatrick, Advanced Calculus, 4.3 Exercise 15): `f, g : ℝ → ℝ` differentiable with `g(x)f′(x) = f(x)g′(x)` for all `x` and `g(x) ≠ 0`; show there is `c ∈ ℝ` with `f(x) = c g(x)` for all `x`. The condition `g(x) ≠ 0` is read as holding for every `x`. The derivative of `f/g` is `(f′g − fg′)/g² = 0`, so `f/g` is constant.

Source: https://math.stackexchange.com/questions/3209931
-/

namespace OMA.S_mse_3209931

theorem main : ∀ f g : ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ g → (∀ x, g x ≠ 0) → (∀ x, g x * deriv f x = f x * deriv g x) → ∃ c : ℝ, ∀ x, f x = c * g x := by
  sorry

end OMA.S_mse_3209931
