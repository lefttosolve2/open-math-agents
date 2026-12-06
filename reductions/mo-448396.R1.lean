import OMAStatements.S_mo_448396

-- Reduction mo-448396.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_448396_R1

open OMA.S_mo_448396

def H1 : Prop := a 1 = 1

def H2 : Prop := a 2 = -1

def H3 : Prop := a 3 = 0

def H4 : Prop := a 4 = 1 ∧ a 5 = 2 ∧ a 6 = 2 ∧ a 7 = -2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_448396.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_448396_R1
