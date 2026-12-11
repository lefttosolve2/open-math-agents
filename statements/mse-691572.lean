import Mathlib

/-!
# If f ≥ cx + d near x₀ with equality at x₀, then f′(x₀) = c

The question: let `f : (a, b) → ℝ` be differentiable, `x₀ ∈ (a, b)`, and `l(x) = cx + d` with `l(x₀) = f(x₀)`. Prove that if `f(x) ≥ l(x)` for all `x ∈ (a, b)` then `f′(x₀) = c`. Stated with `f : ℝ → ℝ` differentiable at `x₀`. The function `f − l` has a local minimum at `x₀`, so its derivative `f′(x₀) − c` vanishes there (Fermat).

Source: https://math.stackexchange.com/questions/691572
-/

namespace OMA.S_mse_691572

theorem main : ∀ (f : ℝ → ℝ) (a b c d x₀ : ℝ), x₀ ∈ Set.Ioo a b → DifferentiableAt ℝ f x₀ → f x₀ = c * x₀ + d → (∀ x ∈ Set.Ioo a b, c * x + d ≤ f x) → deriv f x₀ = c := by
  sorry

end OMA.S_mse_691572
