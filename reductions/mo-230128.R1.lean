import OMAStatements.S_mo_230128

-- Reduction mo-230128.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_230128_R1

open OMA.S_mo_230128

def H1 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → ℝ), Measurable U → (∀ᵐ ω ∂P, 0 < U ω) →
    (∀ t : ℝ, P (U ⁻¹' {t}) = 0) →
    ∀ W : ℝ → Ω → ℝ,
      Measurable (fun p : ℝ × Ω => spike U p.1 p.2)

def H2 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → ℝ), (∀ (k : ℕ) (ts : Fin k → ℝ),
        Measure.map (fun ω i => (spike U (ts i) ω, W (ts i) ω)) P =
        Measure.map (fun ω i => ((0 : ℝ), W (ts i) ω)) P)

def H3 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → ℝ), (∀ t : ℝ, ∀ᵐ ω ∂P, spike U t ω = 0)

def H4 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → ℝ), (∀ᵐ ω ∂P, spike U 0 ω = 0) ∧ (∀ t : ℝ, ∀ ω : Ω,
        Filter.Tendsto (fun _n : ℕ => (spike U t ω, W t ω)) Filter.atTop
          (nhds (spike U t ω, W t ω))) ∧ ¬ (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → spike U t ω = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_230128.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_230128_R1
