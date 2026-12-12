import OMAStatements.S_mo_267038

-- Reduction mo-267038.R1 of Complexity of extending $P_4 $-partition of cubic graphs
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_267038_R1

open OMA.S_mo_267038

def H1 : Prop :=
  InNP Recognition

def H2 : Prop :=
  NPHard Recognition

theorem main : H1 → H2 → type_of% @OMA.S_mo_267038.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_267038_R1
