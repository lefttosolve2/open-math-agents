import OMAStatements.S_oeis_a394750

-- Reduction oeis-a394750.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a394750_R1

open OMA.S_oeis_a394750

def H1 : Prop := a 23 = 752293

def H2 : Prop := a 24 = 1354363

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394750.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_oeis_a394750_R1
