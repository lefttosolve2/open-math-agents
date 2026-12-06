import OMAStatements.S_oeis_a002106

-- Reduction oeis-a002106.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a002106_R1

open OMA.S_oeis_a002106

def H1 : Prop := a 1 = 1

def H2 : Prop := a 2 = 1

def H3 : Prop := a 3 = 2

def H4 : Prop := a 4 = 5 ∧ a 5 = 5 ∧ a 6 = 16 ∧ a 7 = 7 ∧ a 8 = 50 ∧ a 9 = 34 ∧ a 10 = 45 ∧ a 11 = 8 ∧ a 12 = 301

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a002106.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_oeis_a002106_R1
