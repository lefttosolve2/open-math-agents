import OMAStatements.S_mo_418964
import Mathlib

namespace OMA.R_mo_418964_R1

open OMA.S_mo_418964

/-- Sub-goal 1 of the statement: one conjunct of the target. -/
def H1 : Prop := Function.Injective wordMap

/-- Sub-goal 2 of the statement: one conjunct of the target. -/
def H2 : Prop := Set.range wordMap = sanov

/-- The target follows from the sub-goals above. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_418964.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_418964_R1
