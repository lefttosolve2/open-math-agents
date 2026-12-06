import OMAStatements.S_mo_385665

-- Reduction mo-385665.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_385665_R1

open OMA.S_mo_385665

def H1 : Prop := energy G0 = 6

def H2 : Prop := energy G1 = 1 + Real.sqrt 17

def H3 : Prop := energy G2 = 4

def H4 : Prop := energy G3 = 2 * Real.sqrt 5 ∧ energy G4 = 2 * Real.sqrt 2 ∧ energy G5 = 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_385665.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_385665_R1
