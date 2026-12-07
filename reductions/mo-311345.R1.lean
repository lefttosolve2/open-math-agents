import OMAStatements.S_mo_311345

-- Reduction mo-311345.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_311345_R1

open OMA.S_mo_311345

def H1 : Prop := P 0 = 1

def H2 : Prop := P 1 = X

def H3 : Prop := P 2 = X ^ 2 + 2

def H4 : Prop := P 3 = X ^ 3 + 3 * X ∧ P 4 = X ^ 4 + 4 * X ^ 2 + 6 ∧ P 5 = X ^ 5 + 5 * X ^ 3 + 10 * X ∧ P 6 = X ^ 6 + 6 * X ^ 4 + 15 * X ^ 2 + 20

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_311345.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_311345_R1
