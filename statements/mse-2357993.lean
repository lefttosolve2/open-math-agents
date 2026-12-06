import Mathlib

/-!
# If f′ = g and g′ = f, then f(0) = g(0) = 0 forces f = g = 0, and f(0) = 0, g(0) = 1 forces f = sinh, g = cosh

The question: let `f, g : ℝ → ℝ` be differentiable with `f′ = g` and `g′ = f`. First, if `f(0) = g(0) = 0`, prove `f = g = 0`; second, if `f(0) = 0` and `g(0) = 1`, prove `f = sinh` and `g = cosh`. Differentiability with the given derivatives is stated as `HasDerivAt` at every point. For the first part, `(f + g)e^{−x}` and `(f − g)eˣ` have derivative `0`, so they are constant, equal to `0`. The second part applies the first to `f − sinh` and `g − cosh`.

Source: https://math.stackexchange.com/questions/2357993
-/

namespace OMA.S_mse_2357993

theorem main : ∀ f g : ℝ → ℝ, (∀ x, HasDerivAt f (g x) x) → (∀ x, HasDerivAt g (f x) x) → ((f 0 = 0 → g 0 = 0 → ∀ x, f x = 0 ∧ g x = 0) ∧ (f 0 = 0 → g 0 = 1 → ∀ x, f x = Real.sinh x ∧ g x = Real.cosh x)) := by
  sorry

end OMA.S_mse_2357993
