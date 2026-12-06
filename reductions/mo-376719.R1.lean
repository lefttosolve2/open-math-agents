import OMAStatements.S_mo_376719

-- Reduction mo-376719.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_376719_R1

open OMA.S_mo_376719

def H1 : Prop := bracket E F = H

def H2 : Prop := eta E=0

def H3 : Prop := eta F=0

def H4 : Prop := eta H=1 ∧ -(eta (bracket E F)) = -1 ∧ eta (bracket H E)=0 ∧ eta (bracket H F)=0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_376719.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_376719_R1
