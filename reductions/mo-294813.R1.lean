import OMAStatements.S_mo_294813

-- Reduction mo-294813.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_294813_R1

open OMA.S_mo_294813

def H1 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ), (∀ n, Measurable (X n)) → iIndepFun X μ →
    (∀ n, IdentDistrib (X n) (X 0) μ μ) → MemLp (X 0) 2 μ →
    Integrable (allMax X) μ

def H2 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ), ∀ N : ℕ,
      Integrable (runningMax X N) μ

def H3 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ), 0 ≤ (∫ ω, allMax X ω ∂μ) - ∫ ω, runningMax X N ω ∂μ

def H4 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ), (∫ ω, allMax X ω ∂μ) - (∫ ω, runningMax X N ω ∂μ) ≤
        (4 * Real.sqrt 2 / (1 - 1 / Real.sqrt 2)) *
          Real.sqrt (variance (X 0) μ) / Real.sqrt ((N:ℝ)+1) + 4/((N:ℝ)+1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_294813.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_294813_R1
