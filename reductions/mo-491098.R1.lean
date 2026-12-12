import OMAStatements.S_mo_491098

-- Reduction mo-491098.R1 of Does curve shortening flow turn closeness in flat norm to closeness in $C^\infty$?
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_491098_R1

open OMA.S_mo_491098

def H1 : Prop :=
  FixedTimeStability

def H2 : Prop :=
  ExtinctionStability

theorem main : H1 → H2 → type_of% @OMA.S_mo_491098.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_491098_R1
