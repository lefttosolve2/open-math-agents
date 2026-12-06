import OMAStatements.S_mo_501693

-- Reduction mo-501693.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_501693_R1

open OMA.S_mo_501693

def H1 : Prop := SpectralCounterexample

def H2 : Prop := FixedDimension

def H3 : Prop := GrowingDimension

def H4 : Prop := WithoutGaussianAssumption

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_501693.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_501693_R1
