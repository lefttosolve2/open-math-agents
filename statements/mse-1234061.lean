import Mathlib

/-!
# A continuous one-to-one function on ℝ need not be differentiable

The question: must every continuous one-to-one function be differentiable? No. Stated: there is a continuous injective `f : ℝ → ℝ` that is not differentiable. Take `f(x) = 2x + |x|`, which equals `3x` for `x ≥ 0` and `x` for `x ≤ 0`, so it is strictly increasing; if it were differentiable, so would be `|x| = f(x) − 2x`, which fails at `0`.

Source: https://math.stackexchange.com/questions/1234061
-/

namespace OMA.S_mse_1234061

theorem main : ∃ f : ℝ → ℝ, Continuous f ∧ Function.Injective f ∧ ¬ Differentiable ℝ f := by
  sorry

end OMA.S_mse_1234061
