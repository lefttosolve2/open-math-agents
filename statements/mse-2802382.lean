import Mathlib

/-!
# If f(0) = 0 on [0, 1], some |f'(x₀)| bounds |f| on [0, 1]

The question: let `f : [0, 1] → ℝ` be continuous on `[0, 1]` and differentiable on `(0, 1)` with `f(0) = 0`; prove that there is `x₀ ∈ [0, 1]` with `|f'(x₀)| ≥ |f(x)|` for all `x ∈ [0, 1]`. The statement gives `x₀` in the open interval `(0, 1)`, where `f'` exists. Let `c` maximize `|f|` on `[0, 1]`. If `c = 0`, then `f = 0` on `[0, 1]`. Otherwise the mean value theorem on `[0, c]` gives `x₀` with `f'(x₀) = f(c)/c`, so `|f'(x₀)| ≥ |f(c)| ≥ |f(x)|`.

Source: https://math.stackexchange.com/questions/2802382
-/

namespace OMA.S_mse_2802382

theorem main : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) → DifferentiableOn ℝ f (Set.Ioo 0 1) → f 0 = 0 → ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ |deriv f x₀| := by
  sorry

end OMA.S_mse_2802382
