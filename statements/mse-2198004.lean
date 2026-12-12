import Mathlib

/-!
# If f(a) = f(b) = 0, then f(d) = f'(d) for some d ∈ (a,b)

The question: if `f` is continuous, differentiable on `(a,b)` and `f(a) = f(b) = 0`, show there is `d ∈ (a,b)` with `f(d) = f'(d)`. The continuity hypothesis is read as continuity on `[a,b]` (needed for `f(a) = f(b) = 0` to be used), and `a < b` is added. Apply Rolle's theorem to `g(x) = e^{−x} f(x)`: `g'(d) = e^{−d}(f'(d) − f(d)) = 0`.

Source: https://math.stackexchange.com/questions/2198004
-/

namespace OMA.S_mse_2198004

theorem main : ∀ f : ℝ → ℝ, ∀ a b : ℝ, a < b → ContinuousOn f (Set.Icc a b) → DifferentiableOn ℝ f (Set.Ioo a b) → f a = 0 → f b = 0 → ∃ d ∈ Set.Ioo a b, f d = deriv f d := by
  sorry

end OMA.S_mse_2198004
