import OMAStatements.S_mo_499935

-- Reduction mo-499935.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_499935_R1

open OMA.S_mo_499935

def H1 : Prop := SmoothAction

def H2 : Prop := FreeAction

def H3 : Prop := OrbitQuotient

def H4 : Prop := Subduction ∧ ¬ LocalSection

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_499935.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_499935_R1
