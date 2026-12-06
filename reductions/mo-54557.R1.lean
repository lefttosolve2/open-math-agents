import OMAStatements.S_mo_54557

-- Reduction mo-54557.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_54557_R1

open OMA.S_mo_54557

def H1 : Prop := ∀ (H h : ℝ → ℝ), Continuous H →
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-H x)) = 1) →
      ContDiff ℝ ∞ h →
      (∀ x : ℝ, 0 < h x) →
      Integrable (fun x : ℝ => ∫ t in (0 : ℝ)..x, h t) (probMeasure H) →
      (∀ x : ℝ, 0 < optimalWeight H h x)

def H2 : Prop := ∀ (H h : ℝ → ℝ), HasWeightedPoincare (probMeasure H) (optimalWeight H h)

def H3 : Prop := ∀ (H h : ℝ → ℝ), (∫⁻ x : ℝ, ENNReal.ofReal ((optimalWeight H h x) ^ 2 * (h x) ^ 2) ∂(probMeasure H) =
        ∫⁻ x : ℝ, ENNReal.ofReal ((centeredAntideriv H h x) ^ 2) ∂(probMeasure H))

def H4 : Prop := ∀ (H h : ℝ → ℝ), (∀ w : ℝ → ℝ, HasWeightedPoincare (probMeasure H) w →
        ∫⁻ x : ℝ, ENNReal.ofReal ((optimalWeight H h x) ^ 2 * (h x) ^ 2) ∂(probMeasure H) ≤
          ∫⁻ x : ℝ, ENNReal.ofReal ((w x) ^ 2 * (h x) ^ 2) ∂(probMeasure H))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_54557.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_54557_R1
