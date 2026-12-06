import OMAStatements.S_oeis_a000032

-- Reduction oeis-a000032.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a000032_R1

open OMA.S_oeis_a000032

def H1 : Prop := Forberg

def H2 : Prop := PurathFirst

def H3 : Prop := PurathSecond

def H4 : Prop := PurathThird

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a000032.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_oeis_a000032_R1
