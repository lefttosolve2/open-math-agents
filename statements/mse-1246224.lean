import Mathlib

/-!
# The maximum of two differentiable functions need not be differentiable

The question: if `f` and `g` are differentiable real functions, is `h = max(f, g)` differentiable? No. Stated: there are differentiable `f, g : ℝ → ℝ` with `x ↦ max(f(x), g(x))` not differentiable. Take `f(x) = x`, `g(x) = −x`; then `max(f, g) = |x|`, which is not differentiable at `0`.

Source: https://math.stackexchange.com/questions/1246224
-/

namespace OMA.S_mse_1246224

theorem main : ∃ f g : ℝ → ℝ, Differentiable ℝ f ∧ Differentiable ℝ g ∧ ¬ Differentiable ℝ (fun x => max (f x) (g x)) := by
  sorry

end OMA.S_mse_1246224
