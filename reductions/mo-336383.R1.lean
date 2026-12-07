import OMAStatements.S_mo_336383

-- Reduction mo-336383.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_336383_R1

open OMA.S_mo_336383

def H1 : Prop := IsGreatest {n | Achievable 1 n} 1

def H2 : Prop := IsGreatest {n | Achievable 2 n} 3

def H3 : Prop := IsGreatest {n | Achievable 3 n} 6

def H4 : Prop := IsGreatest {n | Achievable 4 n} 9

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_336383.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_336383_R1
