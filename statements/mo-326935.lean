import Mathlib

namespace OMA.S_mo_326935

open MeasureTheory SchwartzMap
open scoped FourierTransform

/-- A tempered distribution `T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)` is represented by a
complex Borel measure if there exist four finite positive Borel measures `μ₁, μ₂, μ₃, μ₄`
(its Jordan decomposition `μ = (μ₁ - μ₂) + i (μ₃ - μ₄)`) representing `T` on all Schwartz
test functions. -/
def IsComplexBorelMeasure {n : ℕ} (T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) : Prop :=
  ∃ (μ₁ μ₂ μ₃ μ₄ : Measure (EuclideanSpace ℝ (Fin n))),
    IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧ IsFiniteMeasure μ₃ ∧ IsFiniteMeasure μ₄ ∧
    ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      T φ = (∫ p, φ p ∂μ₁) - (∫ p, φ p ∂μ₂) +
        Complex.I * ((∫ p, φ p ∂μ₃) - (∫ p, φ p ∂μ₄))

/-- For every positive dimension `n`, if a tempered distribution `T` on `ℝ^n` is
represented by a measurable function `u : ℝ^n → ℂ` via integration against Lebesgue
measure, then its distributional Fourier transform `𝓕 T` is represented by a complex
Borel measure. -/
theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (u : EuclideanSpace ℝ (Fin n) → ℂ),
      Measurable u →
      (∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        Integrable (fun x => u x * ψ x) ∧ T ψ = ∫ x, u x * ψ x) →
      IsComplexBorelMeasure (𝓕 T) := by
  sorry

end OMA.S_mo_326935
