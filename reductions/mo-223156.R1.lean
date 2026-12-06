import OMAStatements.S_mo_223156

-- Reduction mo-223156.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_223156_R1

open OMA.S_mo_223156

def H1 : Prop := S 2 = Set.univ

def H2 : Prop := Avoids 3 9 [4, 5]

def H3 : Prop := Avoids 4 8 [4]

def H4 : Prop := Avoids 5 11 [4, 5, 6, 7] ∧ Avoids 6 9 [4, 5] ∧ Avoids 6 13 [4, 5, 6, 7, 8, 9] ∧ Avoids 7 29 [8, 9, 20, 21] ∧ Avoids 7 43 [10, 16, 17, 26, 27, 33] ∧ Avoids 7 49 [4, 9, 15, 22, 23, 24, 25, 26, 27, 34, 40, 45]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_223156.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_223156_R1
