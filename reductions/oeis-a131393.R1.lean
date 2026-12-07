import OMAStatements.S_oeis_a131393
import Mathlib

namespace OMA.R_oeis_a131393_R1

open OMA.S_oeis_a131393

/-- Sub-goal 1 of the statement: one conjunct of the target. -/
def H1 : Prop := Function.Injective a

/-- Sub-goal 2 of the statement: one conjunct of the target. -/
def H2 : Prop := Set.range a = {m : Nat | 0 < m}

/-- The target follows from the sub-goals above. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131393.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a131393_R1
