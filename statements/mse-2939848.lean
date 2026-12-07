import Mathlib

/-!
# A continuous f with a 4-cycle x₁ → x₂ → x₃ → x₄ → x₁ has a point with f(f(m)) = m

The question: `f : ℝ → ℝ` is continuous, `0 < x₁ < x₂ < x₃ < x₄`, and `f(x₁) = x₂`, `f(x₂) = x₃`, `f(x₃) = x₄`, `f(x₄) = x₁`; prove there is `m ∈ ℝ` with `f(f(m)) = m`. `f(x) − x` is positive at `x₃` and negative at `x₄`, so `f` has a fixed point `c`, and `f(f(c)) = c`.

Source: https://math.stackexchange.com/questions/2939848
-/

namespace OMA.S_mse_2939848

theorem main : ∀ f : ℝ → ℝ, Continuous f → ∀ x₁ x₂ x₃ x₄ : ℝ, 0 < x₁ → x₁ < x₂ → x₂ < x₃ → x₃ < x₄ → f x₁ = x₂ → f x₂ = x₃ → f x₃ = x₄ → f x₄ = x₁ → ∃ m : ℝ, f (f m) = m := by
  sorry

end OMA.S_mse_2939848
