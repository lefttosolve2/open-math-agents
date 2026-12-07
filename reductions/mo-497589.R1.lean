import OMAStatements.S_mo_497589
import Mathlib

namespace OMA.R_mo_497589_R1

open OMA.S_mo_497589

/-- Sub-goal 1 of the statement: one conjunct of the target. -/
def H1 : Prop := (Version1Modular ↔ Version1Fourier)

/-- Sub-goal 2 of the statement: one conjunct of the target. -/
def H2 : Prop := (Version1Fourier ↔ Version2Ideal)

/-- Sub-goal 3 of the statement: one conjunct of the target. -/
def H3 : Prop := (Version2Ideal ↔ Version2Translate)

/-- The target follows from the sub-goals above. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_497589.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_mo_497589_R1
