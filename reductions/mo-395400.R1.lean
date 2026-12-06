import OMAStatements.S_mo_395400

-- Reduction mo-395400.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_395400_R1

open OMA.S_mo_395400

def H1 : Prop := ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℝ), Measurable X → Integrable X μ →
      IsLUB (primalValues μ X) (primalValue μ X)

def H2 : Prop := ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℝ), IsGLB (scalarDualValues μ X) (primalValue μ X)

def H3 : Prop := ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℝ), IsGLB (pointwiseDualValues μ X) (primalValue μ X)

def H4 : Prop := ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℝ), ((∃ Q : Ω → ℝ, Box μ Q ∧ 0 < moment μ X Q) →
        ∃ ℓ : ℝ, 0 ≤ ℓ ∧ scalarDual μ X ℓ = primalValue μ X) ∧ (X ≤ᵐ[μ] 0 → ∀ ℓ : ℝ,
        scalarDual μ X ℓ = primalValue μ X ↔ ∀ᵐ ω ∂μ, X ω = 0 ∨ 1 + ℓ * X ω ≤ 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_395400.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_395400_R1
