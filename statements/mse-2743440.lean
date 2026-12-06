import Mathlib

/-!
# If f is differentiable at 0, then (f(x²) − f(0))/x → 0

The question: let `f : ℝ → ℝ` be differentiable at `0`; prove that `lim_{x→0} (f(x²) − f(0))/x = 0`. For `x ≠ 0` the quotient is `x · (f(x²) − f(0))/x²`; the second factor tends to `f′(0)` because `x² → 0` with `x² ≠ 0`, and the first tends to `0`.

Source: https://math.stackexchange.com/questions/2743440
-/

namespace OMA.S_mse_2743440

theorem main : ∀ f : ℝ → ℝ, DifferentiableAt ℝ f 0 → Filter.Tendsto (fun x : ℝ => (f (x ^ 2) - f 0) / x) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  sorry

end OMA.S_mse_2743440
