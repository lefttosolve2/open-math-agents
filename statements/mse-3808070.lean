import Mathlib

/-!
# If xy − y² ≤ f(x) − f(y) ≤ x² − xy for all x, y, then f is continuous

The question: `f : ℝ → ℝ` satisfies `xy − y² ≤ f(x) − f(y) ≤ x² − xy` for all real `x, y`; prove `f` is continuous. With `y = x₀`, `x₀(x − x₀) ≤ f(x) − f(x₀) ≤ x(x − x₀)`, so `|f(x) − f(x₀)| ≤ (|x| + |x₀|)|x − x₀| → 0`.

Source: https://math.stackexchange.com/questions/3808070
-/

namespace OMA.S_mse_3808070

theorem main : ∀ f : ℝ → ℝ, (∀ x y : ℝ, x * y - y ^ 2 ≤ f x - f y ∧ f x - f y ≤ x ^ 2 - x * y) → Continuous f := by
  sorry

end OMA.S_mse_3808070
