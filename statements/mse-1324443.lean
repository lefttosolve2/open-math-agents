import Mathlib

/-!
# If f(a) = f(b) = 0, then f′(c) = π f(c) for some c ∈ (a, b)

The question: let `f` be continuous and differentiable with `f(a) = f(b) = 0`; show that `f′(c) = πf(c)` for some `c ∈ (a, b)`. Stated for `a < b`, `f` continuous on `[a, b]` and differentiable on `(a, b)`. Apply Rolle's theorem to `g(x) = e^{−πx} f(x)`: `g′(c) = e^{−πc}(f′(c) − πf(c)) = 0`.

Source: https://math.stackexchange.com/questions/1324443
-/

namespace OMA.S_mse_1324443

theorem main : ∀ (f : ℝ → ℝ) (a b : ℝ), a < b → ContinuousOn f (Set.Icc a b) → DifferentiableOn ℝ f (Set.Ioo a b) → f a = 0 → f b = 0 → ∃ c ∈ Set.Ioo a b, deriv f c = Real.pi * f c := by
  sorry

end OMA.S_mse_1324443
