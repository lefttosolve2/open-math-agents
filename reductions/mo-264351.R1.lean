import OMAStatements.S_mo_264351

-- Reduction mo-264351.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_264351_R1

open OMA.S_mo_264351

def H1 : Prop := (∀ x y z (s : Fin 3 → Bool), (fun i ↦ !(s i)) ≠ s ∧
      energy x y z (fun i ↦ !(s i)) = energy x y z s)

def H2 : Prop := (∀ x y z, Finset.univ.image (energy x y z) = energyLevels x y z)

def H3 : Prop := (∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c →
      gap a b c = 2*(a+b) ∧ gap a b (-c) = 2*(b-a))

def H4 : Prop := (∀ q : Coupling, exponent q ≤ (16/3)*squareSum q) ∧ (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (M : ℝ), 0 ≤ M →
      (∀ᵐ x ∂μ, |x| ≤ M) →
      (∀ᵐ q ∂(μ.prod (μ.prod μ)), ENNReal.ofReal (Real.exp (-16*M^2)) ≤ boundedAccept M q ∧
        boundedAccept M q ≤ 1) ∧
      (μ.prod (μ.prod μ)).withDensity (boundedAccept M) =
        ENNReal.ofReal (Real.exp (-16*M^2)) • target μ) ∧ (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [IsFiniteMeasure (tilted μ)],
      (∀ q, tiltAccept q ≤ 1) ∧
      ((tilted μ).prod ((tilted μ).prod (tilted μ))).withDensity tiltAccept = target μ) ∧ target (gaussianReal 0 1) Set.univ = ⊤

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_264351.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_264351_R1
