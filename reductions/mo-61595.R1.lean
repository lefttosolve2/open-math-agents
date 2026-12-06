import OMAStatements.S_mo_61595

-- Reduction mo-61595.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_61595_R1

open OMA.S_mo_61595

def H1 : Prop := (∀ i, (barbell i).length = (thetaGraph i).length)

def H2 : Prop := (∀ a b, boundaryCount barbell a b = 3)

def H3 : Prop := (∀ a b, boundaryCount thetaGraph a b = 1 ∨ boundaryCount thetaGraph a b = 3)

def H4 : Prop := boundaryCount thetaGraph false false = 1 ∧ boundaryCount thetaGraph false true = 3

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_61595.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_61595_R1
