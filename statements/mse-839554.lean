import Mathlib

/-!
# If f(f(x₀)) = x₀ for a continuous f : ℝ → ℝ, then f has a fixed point

The question: `f` is continuous and `f(f(x₀)) = x₀` for some `x₀`; prove that `f` has a fixed point. Stated for `f : ℝ → ℝ`. With `g(x) = f(x) − x`, `g(x₀) = f(x₀) − x₀` and `g(f(x₀)) = x₀ − f(x₀)` have opposite signs, so `g` vanishes between them by the intermediate value theorem.

Source: https://math.stackexchange.com/questions/839554
-/

namespace OMA.S_mse_839554

theorem main : ∀ f : ℝ → ℝ, Continuous f → ∀ x₀ : ℝ, f (f x₀) = x₀ → ∃ c : ℝ, f c = c := by
  sorry

end OMA.S_mse_839554
