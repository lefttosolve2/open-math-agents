import OMAStatements.S_mo_446170

-- Reduction mo-446170.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_446170_R1

open OMA.S_mo_446170

def H1 : Prop := (IsBasis2 (1, 0) (0, 1) ∧ polar (1, 0) (0, 1) = 0)

def H2 : Prop := (IsBasis2 (1, 1) (1, -1) ∧ polar (1, 1) (1, -1) = 0)

def H3 : Prop := LineIso (1, 0) (0, 1)

def H4 : Prop := ¬ LineIso (0, 1) (1, 1) ∧ LineIso (1, 1) (1, -1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_446170.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_446170_R1
