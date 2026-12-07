import Mathlib

/-!
# If f is continuous and f(x) = x has no solution, neither has f(f(x)) = x

The question: `f : ℝ → ℝ` is continuous and `f(x) = x` has no real solution; show `f(f(x)) = x` has none. If `f(f(x)) = x`, then `g(t) = f(t) − t` takes the opposite values `f(x) − x` and `x − f(x)` at `x` and `f(x)`, so by the intermediate value theorem `g` vanishes somewhere, a contradiction.

Source: https://math.stackexchange.com/questions/1812114
-/

namespace OMA.S_mse_1812114

theorem main : ∀ f : ℝ → ℝ, Continuous f → (∀ x, f x ≠ x) → ∀ x, f (f x) ≠ x := by
  sorry

end OMA.S_mse_1812114
