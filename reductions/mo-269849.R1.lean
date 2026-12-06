import OMAStatements.S_mo_269849

-- Reduction mo-269849.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_269849_R1

open OMA.S_mo_269849

def H1 : Prop := ∀ {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
      [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
      (X : ℕ → Ω₁ → ℝ) (Y : ℕ → Ω₂ → ℝ), (∀ i, Measurable (X i)) →
      iIndepFun X P₁ →
      (∀ i, P₁.map (X i) = gaussianReal 1 1) →
      (∀ i, Measurable (Y i)) →
      iIndepFun Y P₂ →
      (∀ i, P₂.map (Y i) = gaussianReal 4 4) →
      (∃ t₁ : Ω₁ → ℕ, Measurable t₁ ∧ ∀ᵐ ω ∂P₁, IsUniqueMinimizer X t₁ ω)

def H2 : Prop := ∀ {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
      [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
      (X : ℕ → Ω₁ → ℝ) (Y : ℕ → Ω₂ → ℝ), (∃ t₂ : Ω₂ → ℕ, Measurable t₂ ∧ ∀ᵐ ω ∂P₂, IsUniqueMinimizer Y t₂ ω)

def H3 : Prop := ∀ {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
      [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
      (X : ℕ → Ω₁ → ℝ) (Y : ℕ → Ω₂ → ℝ), ∀ (t₁ : Ω₁ → ℕ) (t₂ : Ω₂ → ℕ),
        Measurable t₁ →
        (∀ᵐ ω ∂P₁, IsUniqueMinimizer X t₁ ω) →
        Measurable t₂ →
        (∀ᵐ ω ∂P₂, IsUniqueMinimizer Y t₂ ω) →
        P₁ {ω | t₁ ω = 0} < P₂ {ω | t₂ ω = 0}

def H4 : Prop := ∀ {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
      [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
      (X : ℕ → Ω₁ → ℝ) (Y : ℕ → Ω₂ → ℝ), (¬ ∃ a b : ℝ, P₁.map (fun ω => a * (t₁ ω : ℝ) + b) = P₂.map (fun ω => (t₂ ω : ℝ))) ∧ Integrable (fun ω => (t₁ ω : ℝ)) P₁ ∧ Integrable (fun ω => (t₂ ω : ℝ)) P₂ ∧ 4 * ∫ ω, (t₂ ω : ℝ) ∂P₂ < ∫ ω, (t₁ ω : ℝ) ∂P₁

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_269849.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_269849_R1
