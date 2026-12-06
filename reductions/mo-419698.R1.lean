import OMAStatements.S_mo_419698

-- Reduction mo-419698.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_419698_R1

open OMA.S_mo_419698

def H1 : Prop := f 1 = 1

def H2 : Prop := f 2 = 2

def H3 : Prop := f 3 = 2

def H4 : Prop := f 4 = 8 ∧ f 5 = 8 ∧ f 6 = 16

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_419698.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_419698_R1
