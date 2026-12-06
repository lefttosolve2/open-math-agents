import OMAStatements.S_mo_97280

-- Reduction mo-97280.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_97280_R1

open OMA.S_mo_97280

def H1 : Prop := f (Nat.ofDigits 3 [2, 2, 1]) 3 = some 0

def H2 : Prop := f (Nat.ofDigits 7 [3, 0, 6, 1, 6, 5]) 7 = some 2

def H3 : Prop := f (Nat.ofDigits 5 [3, 2, 1]) 5 = none

def H4 : Prop := f (Nat.ofDigits 7 [1, 3, 3, 6, 1, 3, 4, 3, 6, 1, 5, 6]) 7 = some 3

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_97280.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_97280_R1
