import Mathlib

/-!
# If f(0) > 0, f(1) = 1 and f′(1) > 1, then f has a fixed point in (0, 1)

The question: `f` is differentiable on `(−1, 2)` with `f(0) > 0`, `f(1) = 1` and `f′(1) > 1`; show that `f` has a fixed point in `(0, 1)`. Here `f : ℝ → ℝ` is differentiable at each point of `(−1, 2)`. Since the slope `(f(y) − 1)/(y − 1) → f′(1) > 1`, some `y ∈ (0, 1)` has `f(y) < y`; `f(x) − x` is positive at `0` and negative at `y`, so it vanishes in `(0, y)`.

Source: https://math.stackexchange.com/questions/3552744
-/

namespace OMA.S_mse_3552744

theorem main : ∀ f : ℝ → ℝ, (∀ x ∈ Set.Ioo (-1 : ℝ) 2, DifferentiableAt ℝ f x) → 0 < f 0 → f 1 = 1 → 1 < deriv f 1 → ∃ x ∈ Set.Ioo (0 : ℝ) 1, f x = x := by
  sorry

end OMA.S_mse_3552744
