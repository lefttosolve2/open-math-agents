import Mathlib

/-!
# sin θ/(1 + cos θ) + (1 + cos θ)/sin θ = 2/sin θ

The question: prove `sin θ/(1 + cos θ) + (1 + cos θ)/sin θ = 2/sin θ`. Stated where the fractions are defined: `sin θ ≠ 0` and `1 + cos θ ≠ 0`. Over the common denominator the numerator is `sin²θ + (1 + cos θ)² = 2(1 + cos θ)`.

Source: https://math.stackexchange.com/questions/726442
-/

namespace OMA.S_mse_726442

theorem main : ∀ θ : ℝ, Real.sin θ ≠ 0 → 1 + Real.cos θ ≠ 0 → Real.sin θ / (1 + Real.cos θ) + (1 + Real.cos θ) / Real.sin θ = 2 / Real.sin θ := by
  sorry

end OMA.S_mse_726442
