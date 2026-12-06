import OMAStatements.S_mo_66904

-- Reduction mo-66904.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_66904_R1

open OMA.S_mo_66904

def H1 : Prop := (∀ (d : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (T : (Fin d → ℝ) →ₗ[ℝ] E),
      infL2Sq T = dualSupSq T ∧
      (∀ {Ω : Type v} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        (F : Ω → Fin d → ℝ), IsL2Isometry μ F →
          infL2Sq T ≤ ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ) ∧
      (∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
        IsParsevalFrame v ∧
        IsL2Isometry MeasureTheory.Measure.count v ∧
        ∑ k : Fin N, ‖T (v k)‖ ^ 2 = infL2Sq T ∧
        ∫ k, ‖T (v k)‖ ^ 2 ∂MeasureTheory.Measure.count = infL2Sq T))

def H2 : Prop := (∀ (d : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (T : (Fin d → ℝ) →ₗ[ℝ] E),
      0 ≤ alpha T ∧
      (∀ c : ℝ, alpha (c • T) = |c| * alpha T) ∧
      (∀ w : Fin d → ℝ, ‖T w‖ ≤ alpha T * Real.sqrt (∑ i : Fin d, (w i) ^ 2)) ∧
      alpha T ≤ Real.sqrt (∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2) ∧
      (alpha T = 0 ↔ T = 0))

def H3 : Prop := (∀ (d : ℕ) {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (T : (Fin d → ℝ) →ₗ[ℝ] E),
      infL2Sq T = ∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2 ∧
      (∀ {Ω : Type v} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        (F : Ω → Fin d → ℝ), IsL2Isometry μ F →
          ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ = ∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2))

def H4 : Prop := (alpha (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 1) ∧ ((∀ w : Fin 2 → ℝ, ‖mercedesBenzMap w‖ ≤ Real.sqrt (w 0 ^ 2 + w 1 ^ 2)) ∧
      ‖mercedesBenzMap ![1, 0]‖ = 1 ∧
      infL2Sq mercedesBenzMap = 3 / 2 ∧
      1 < alpha mercedesBenzMap) ∧ (alpha counterexampleT1 ≤ Real.sqrt 2 ∧
      alpha counterexampleT2 ≤ Real.sqrt 2 ∧
      Real.sqrt 2 * (1 + Real.sqrt 2) ≤ alpha (counterexampleT1 + counterexampleT2) ∧
      alpha counterexampleT1 + alpha counterexampleT2 <
        alpha (counterexampleT1 + counterexampleT2))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_66904.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_66904_R1
