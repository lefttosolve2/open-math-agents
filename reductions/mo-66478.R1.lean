import OMAStatements.S_mo_66478

-- Reduction mo-66478.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_66478_R1

open OMA.S_mo_66478

def H1 : Prop := (powers 1 2).card = 1

def H2 : Prop := (powers 2 2).card = 3

def H3 : Prop := (powers 3 2).card = 12

def H4 : Prop := (powers 4 2).card = 100 ∧ (powers 1 3).card = 1 ∧ (powers 2 3).card = 4 ∧ (powers 3 3).card = 19 ∧ (powers 4 3).card = 116

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_66478.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_66478_R1
