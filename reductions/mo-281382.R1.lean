import OMAStatements.S_mo_281382

-- Reduction mo-281382.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_281382_R1

open OMA.S_mo_281382

def H1 : Prop := (pts (1/2, 1/2) (1/2)).ncard = 4

def H2 : Prop := (pts (1/6, 1/6) (625/18)).ncard = 5

def H3 : Prop := (pts (1/2, 0) (25/4)).ncard = 6

def H4 : Prop := (pts (9/22, 5/22) (138125/242)).ncard = 7 ∧ (pts (1/2, 1/2) (5/2)).ncard = 8 ∧ (pts (1/6, 1/6) (4225/18)).ncard = 9 ∧ (pts (1/2, 0) (625/4)).ncard = 10

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_281382.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_281382_R1
