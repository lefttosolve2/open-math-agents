import OMAStatements.S_mo_441400

-- Reduction mo-441400.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_441400_R1

open OMA.S_mo_441400

def H1 : Prop := ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : ℝ≥0 → Ω → ℝ), IsBrownianReal X P → IsBrownianReal Y P →
    IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P →
    ∀ R : ℝ, 0 < R →
    (∀ γ₁ γ₂ : ℝ, 0 < γ₁ → 0 < γ₂ →
      Tendsto (fun u : ℝ => expectedSausage P X Y R γ₁ γ₂ u *
        (min γ₁ γ₂ * Real.log u) / (Real.pi * u ^ (γ₁ + γ₂))) atTop (𝓝 1))

def H2 : Prop := ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : ℝ≥0 → Ω → ℝ), (0 < expectedArea P X Y 1 1 (horizontalSegment R) ∧
      ∀ γ : ℝ, 0 < γ →
        Tendsto (fun u : ℝ => expectedSausage P X Y R 0 γ u / u ^ γ) atTop
          (𝓝 (expectedArea P X Y 1 1 (horizontalSegment R))))

def H3 : Prop := ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : ℝ≥0 → Ω → ℝ), (0 < expectedArea P X Y 1 1 (verticalSegment R) ∧
      ∀ γ : ℝ, 0 < γ →
        Tendsto (fun u : ℝ => expectedSausage P X Y R γ 0 u / u ^ γ) atTop
          (𝓝 (expectedArea P X Y 1 1 (verticalSegment R))))

def H4 : Prop := ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : ℝ≥0 → Ω → ℝ), (∀ u : ℝ, 0 < u →
      expectedSausage P X Y R 0 0 u = expectedArea P X Y 1 1 (openDisk R))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_441400.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_441400_R1
