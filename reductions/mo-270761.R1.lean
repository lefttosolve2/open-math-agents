import OMAStatements.S_mo_270761

-- Reduction mo-270761.R1 of Torus Graph Dynamics
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_270761_R1

open OMA.S_mo_270761

def H1 : Prop :=
  normalLimit countLaw

def H2 : Prop :=
  normalLimit ratioLaw

theorem main : H1 → H2 → type_of% @OMA.S_mo_270761.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_270761_R1
