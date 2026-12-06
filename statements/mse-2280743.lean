import Mathlib

/-!
# If f is continuous at 0, then g(x) = x f(x) is differentiable at 0 with g′(0) = f(0)

The question: let `f : ℝ → ℝ` be continuous at `0` and `g(x) = x f(x)`; prove `g` is differentiable at `0`. Stated with the value of the derivative, `g′(0) = f(0)`: the difference quotient `(g(t) − g(0))/t = f(t)` tends to `f(0)`.

Source: https://math.stackexchange.com/questions/2280743
-/

namespace OMA.S_mse_2280743

theorem main : ∀ f : ℝ → ℝ, ContinuousAt f 0 → HasDerivAt (fun x => x * f x) (f 0) 0 := by
  sorry

end OMA.S_mse_2280743
