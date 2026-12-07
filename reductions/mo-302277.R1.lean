import OMAStatements.S_mo_302277

-- Reduction mo-302277.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_302277_R1

open OMA.S_mo_302277

def H1 : Prop := RayleighAndRobertsonObstruction

def H2 : Prop := CommutingPerturbationClassicality

def H3 : Prop := SpectralClusterCommutatorClassicality

def H4 : Prop := PauliExactThreshold ∧ GaussianWavePacketMinUncertainty

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_302277.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_302277_R1
