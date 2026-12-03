import Mathlib

/-!
# f < g near a point where both are continuous and f(a) < g(a)

The question asks for a proof that if `f` and `g` are continuous at `a` with `f(a) < g(a)`, then `f(x) < g(x)` on some neighbourhood of `a`.
Formalized here: `f x < g x` holds eventually along `nhds a`.

Source: https://math.stackexchange.com/questions/348223
-/

namespace OMA.S_mse_348223

theorem main : ∀ (f g : ℝ → ℝ) (a : ℝ), ContinuousAt f a → ContinuousAt g a → f a < g a → Filter.Eventually (fun x => f x < g x) (nhds a) := by
  sorry

end OMA.S_mse_348223
