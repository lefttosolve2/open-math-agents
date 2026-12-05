import Mathlib

namespace OMA.S_mo_265601
open MeasureTheory
open scoped ContDiff

/-- Hörmander's hypoellipticity theorem for complex coefficients.
Source: https://mathoverflow.net/questions/265601

Counterexample to the direct complex extension of the bracket criterion, on
U = ℝ, with constant vector fields X₁ = a ∂ₓ, X₂ = b ∂ₓ, zero drift,
and zero potential. Their values already span the complexified tangent
line at every point, so no brackets are needed. Nevertheless there is a
continuous weak solution of (X₁² + X₂²)u = 0 with no smooth representative.
The integral is the distributional equation, using the bilinear transpose
of this constant-coefficient second-order operator on compactly supported
smooth test functions. -/
theorem main : ∃ (a b : ℂ) (u : ℝ → ℂ),
    Submodule.span ℂ ({a, b} : Set ℂ) = ⊤ ∧ Continuous u ∧
    (∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x : ℝ, u x * (a^2 * deriv (deriv φ) x + b^2 * deriv (deriv φ) x)) = 0) ∧
    ¬ ∃ v : ℝ → ℂ, ContDiff ℝ ∞ v ∧ u =ᵐ[volume] v := by
  sorry

end OMA.S_mo_265601
