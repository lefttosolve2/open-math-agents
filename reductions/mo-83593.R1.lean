import OMAStatements.S_mo_83593

-- Reduction mo-83593.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_83593_R1

open OMA.S_mo_83593

def H1 : Prop := Topology.IsEmbedding (stoneCechUnit : ℝ → StoneCech ℝ)

def H2 : Prop := MeasurableSet realImage

def H3 : Prop := (∀ f : ℝ →ᵇ ℝ, (∀ x : ℝ, extend f (stoneCechUnit x) = f x) ∧
      ∀ g : C(StoneCech ℝ, ℝ), (∀ x : ℝ, g (stoneCechUnit x) = f x) → g = extend f)

def H4 : Prop := (∀ L : (ℝ →ᵇ ℝ) →L[ℝ] ℝ, ∃! μ : SignedMeasure (StoneCech ℝ),
      IsRadon μ ∧ Represents L μ) ∧ (∀ μ : SignedMeasure (StoneCech ℝ), IsRadon μ →
      ∃! L : (ℝ →ᵇ ℝ) →L[ℝ] ℝ, Represents L μ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_83593.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_83593_R1
