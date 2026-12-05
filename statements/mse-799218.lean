import Mathlib

/-!
# If f is continuous on [0, 1], differentiable on (0, 1), f(1) = 0, then c f′(c) + f(c) = 0 for some c

The question: let `f` be continuous on `[0, 1]` and differentiable on `(0, 1)` with `f(1) = 0`; prove that `c f′(c) + f(c) = 0` for some `c`. Here `c ∈ (0, 1)`. Apply Rolle's theorem to `g(x) = x f(x)`, which vanishes at `0` and `1`, with `g′(x) = f(x) + x f′(x)`.

Source: https://math.stackexchange.com/questions/799218
-/

namespace OMA.S_mse_799218

theorem main : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) → DifferentiableOn ℝ f (Set.Ioo 0 1) → f 1 = 0 → ∃ c ∈ Set.Ioo (0 : ℝ) 1, c * deriv f c + f c = 0 := by
  sorry

end OMA.S_mse_799218
