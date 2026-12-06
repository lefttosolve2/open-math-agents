import OMAStatements.S_mo_301108

-- Reduction mo-301108.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_301108_R1

open OMA.S_mo_301108

def H1 : Prop := FreeEnergyVarianceIdentity

def H2 : Prop := RaoBlackwellBoltzmann

def H3 : Prop := OptimalControlVariates

def H4 : Prop := AntitheticBoltzmann ∧ SoftmaxLipschitzAndGaussianStein

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_301108.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_301108_R1
