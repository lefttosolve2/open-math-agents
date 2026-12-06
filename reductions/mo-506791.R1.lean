import OMAStatements.S_mo_506791

-- Reduction mo-506791.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_506791_R1

open OMA.S_mo_506791

def H1 : Prop := HasCoproducts.{u} Family.{u}

def H2 : Prop := steps.{u}.ContainsIdentities

def H3 : Prop := steps.{u}.IsStableUnderCoproducts.{u}

def H4 : Prop := LocallySmall.{u} steps.{u}.Localization ∧ ¬ PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) steps.{u}.Q

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_506791.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_506791_R1
