import OMAStatements.S_mo_503733

namespace OMA.R_mo_503733_R1

open OMA.S_mo_503733 MeasureTheory Set Filter
open scoped ContDiff Topology

/-- In dimension one, every square-integrable field can be approximated by gradients. -/
def H1 : Prop := ∀ (Ω : Set (Space 1)) (ρ : Space 1 → ℝ) (v : Space 1 → Space 1),
  IntegrableOn ρ Ω → MemLp v 2 (densityMeasure Ω ρ) →
  ∃ φ : ℕ → Space 1 → ℝ,
    (∀ n, ContDiffOn ℝ 1 (φ n) (closure Ω)) ∧
    Tendsto (fun n =>
      ∫ x, ‖v x - gradient (φ n) x‖ ^ 2 ∂(densityMeasure Ω ρ)) atTop (𝓝 0)

/-- In dimensions at least two the distributional identity remains available. -/
def H2 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (Ω : Set (Space d)), Ω.Nonempty →
  Bornology.IsBounded Ω → smoothDomain Ω →
  ∀ (ρ : Space d → ℝ) (v : Space d → Space d),
    IntegrableOn ρ Ω → (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ ρ x) →
    (∫ x in Ω, ρ x) = 1 → hasLogDerivative Ω ρ v →
    MemLp v 2 (densityMeasure Ω ρ) →
    ∃ φ : ℕ → Space d → ℝ,
      (∀ n, ContDiffOn ℝ 1 (φ n) (closure Ω)) ∧
      Tendsto (fun n =>
        ∫ x, ‖v x - gradient (φ n) x‖ ^ 2 ∂(densityMeasure Ω ρ)) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_503733.main := by
  intro hOne hMany d hd Ω hNonempty hBound hSmooth ρ v hρ hNonneg hMass hLog hv
  by_cases h : d = 1
  · subst d
    exact hOne Ω ρ v hρ hv
  · exact hMany d (by omega) Ω hNonempty hBound hSmooth ρ v hρ hNonneg hMass hLog hv

end OMA.R_mo_503733_R1
