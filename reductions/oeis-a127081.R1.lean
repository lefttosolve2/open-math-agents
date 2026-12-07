import OMAStatements.S_oeis_a127081

-- Reduction oeis-a127081.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a127081_R1

open OMA.S_oeis_a127081

def H1 : Prop := a 5 = 32

def H2 : Prop := a 24 = 144855

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a127081.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_oeis_a127081_R1
