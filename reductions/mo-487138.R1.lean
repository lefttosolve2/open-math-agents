import OMAStatements.S_mo_487138

-- Reduction mo-487138.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_487138_R1

open OMA.S_mo_487138

def H1 : Prop := (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (x : ℕ → H →L[ℂ] H) (x₀ : H →L[ℂ] H),
      Tendsto (fun n : ℕ => schatten2Norm (x n - x₀)) atTop (𝓝 0) →
      schatten1Norm x₀ ≤ liminf (fun n : ℕ => schatten1Norm (x n)) atTop)

def H2 : Prop := (∀ (d : ℕ), 0 < d →
      let H := Lp ℂ 2 (volume : Measure (Fin d → ℝ))
      ∃ (x : ℕ → H →L[ℂ] H) (x₀ : H →L[ℂ] H),
        (∀ n : ℕ, schatten1Norm (x n) < ⊤) ∧
        schatten2Norm x₀ < ⊤ ∧
        Tendsto (fun n : ℕ => schatten2Norm (x n - x₀)) atTop (𝓝 0) ∧
        schatten1Norm x₀ = ⊤)

def H3 : Prop := (∀ (d : ℕ), 0 < d →
      let H := Lp ℂ 2 (volume : Measure (Fin d → ℝ))
      ∃ (x : ℕ → H →L[ℂ] H) (x₀ : H →L[ℂ] H),
        (∀ n : ℕ, schatten1Norm (x n) = 1) ∧
        schatten2Norm x₀ < ⊤ ∧
        Tendsto (fun n : ℕ => schatten2Norm (x n - x₀)) atTop (𝓝 0) ∧
        schatten1Norm x₀ = 0)

def H4 : Prop := (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
        (X : ℕ → Ω → H →L[ℂ] H) (X₀ : Ω → H →L[ℂ] H),
      (∀ n : ℕ, AEMeasurable (fun ω : Ω => schatten1Norm (X n ω)) μ) →
      (∀ n : ℕ, AEMeasurable (fun ω : Ω => schatten2Norm (X n ω - X₀ ω)) μ) →
      Tendsto (fun n : ℕ => ∫⁻ ω : Ω, schatten2Norm (X n ω - X₀ ω) ∂μ) atTop (𝓝 0) →
      ∫⁻ ω : Ω, schatten1Norm (X₀ ω) ∂μ ≤
        liminf (fun n : ℕ => ∫⁻ ω : Ω, schatten1Norm (X n ω) ∂μ) atTop)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_487138.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_487138_R1
