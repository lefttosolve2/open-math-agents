import OMAStatements.S_mo_78215

-- Reduction mo-78215.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_78215_R1

open OMA.S_mo_78215

def H1 : Prop := stepMinus {5, 7} = {2, 5, 7, 17}

def H2 : Prop := stepMinus {2, 5, 7, 17} = {2, 5, 7, 17, 29, 41}

def H3 : Prop := stepMinus {5, 11} = {2, 3, 5, 11}

def H4 : Prop := stepMinus {2, 3, 5, 11} = {2, 3, 5, 7, 11, 47} ∧ stepMinus {2, 3, 5, 7, 11, 47} = {2, 3, 5, 7, 11, 47, 151, 719} ∧ stepMinus {2, 3, 5, 7, 11, 47, 151, 719} ≠
      {2, 3, 5, 7, 11, 47, 67, 79, 151, 719, 1249, 1783} ∧ stepPlus {2, 3, 5, 7, 11, 47, 151, 719} =
      {2, 3, 5, 7, 11, 47, 67, 79, 151, 719, 1249, 1783}

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_78215.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_78215_R1
