import Mathlib

/-!
# If x₁, x₂, x₃ are the roots of x³ + px + q, then x₁³ + x₂³ + x₃³ = 3x₁x₂x₃

The question: prove that if `x₁, x₂, x₃` are the roots of `x³ + px + q = 0`, then `x₁³ + x₂³ + x₃³ = 3x₁x₂x₃`. "The roots" is taken with multiplicity, as in the question: `x³ + px + q = (x − x₁)(x − x₂)(x − x₃)` for all `x`, over `ℂ`. Comparing the `x²` coefficients (evaluating at `0`, `1`, `−1`) gives `x₁ + x₂ + x₃ = 0`, and `a³ + b³ + c³ − 3abc = (a + b + c)(a² + b² + c² − ab − bc − ca)`.

Source: https://math.stackexchange.com/questions/2815985
-/

namespace OMA.S_mse_2815985

theorem main : ∀ p q x₁ x₂ x₃ : ℂ, (∀ x : ℂ, x ^ 3 + p * x + q = (x - x₁) * (x - x₂) * (x - x₃)) → x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3 = 3 * x₁ * x₂ * x₃ := by
  sorry

end OMA.S_mse_2815985
