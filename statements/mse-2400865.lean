import Mathlib

/-!
# If h(u, v) = f(sin u + cos v), then h_u sin v + h_v cos u = 0

The question: prove that if `h(u, v) = f(sin u + cos v)` then `h_u sin v + h_v cos u = 0`. Added hypothesis: `f : ℝ → ℝ` is differentiable, which the partial derivatives need. The partials are written as derivatives of the one-variable sections. By the chain rule `h_u = f′(sin u + cos v) cos u` and `h_v = −f′(sin u + cos v) sin v`.

Source: https://math.stackexchange.com/questions/2400865
-/

namespace OMA.S_mse_2400865

theorem main : ∀ f : ℝ → ℝ, Differentiable ℝ f → ∀ u v : ℝ, deriv (fun u' => f (Real.sin u' + Real.cos v)) u * Real.sin v + deriv (fun v' => f (Real.sin u + Real.cos v')) v * Real.cos u = 0 := by
  sorry

end OMA.S_mse_2400865
