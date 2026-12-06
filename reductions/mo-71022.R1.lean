import OMAStatements.S_mo_71022

-- Reduction mo-71022.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_71022_R1

open OMA.S_mo_71022

def H1 : Prop := (IsWord 2 3 4 [1, 2, 2, 1, 2, 3, 3, 3, 3] ∧ ¬ Entangled [1, 2, 2, 1, 2, 3, 3, 3, 3])

def H2 : Prop := (IsWord 2 3 4 [1, 1, 2, 3, 2, 3, 3, 3, 2] ∧ ¬ Entangled [1, 1, 2, 3, 2, 3, 3, 3, 2])

def H3 : Prop := (IsWord 2 3 4 [1, 2, 3, 2, 1, 3, 3, 3, 2] ∧ Entangled [1, 2, 3, 2, 1, 3, 3, 3, 2])

def H4 : Prop := (IsWord 2 3 4 [3, 1, 1, 3, 2, 2, 2, 3, 3] ∧ Entangled [3, 1, 1, 3, 2, 2, 2, 3, 3])

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_71022.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_71022_R1
