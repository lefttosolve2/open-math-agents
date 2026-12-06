import OMAStatements.S_mo_500625

-- Reduction mo-500625.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_500625_R1

open OMA.S_mo_500625

def H1 : Prop := PositiveClaim.{u, v}

def H2 : Prop := TopologicalSpace.SeparableSpace H

def H3 : Prop := ¬ TopologicalSpace.SeparableSpace Y

def H4 : Prop := Counterexample H ∧ ¬ TopologicalSpace.SeparableSpace (H × Y) ∧ Counterexample (H × Y)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_500625.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_500625_R1
