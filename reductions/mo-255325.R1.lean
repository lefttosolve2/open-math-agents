import OMAStatements.S_mo_255325
import Mathlib

namespace OMA.R_mo_255325_R1

open OMA.S_mo_255325

/-- Sub-goal 1 of the statement: one conjunct of the target. -/
def H1 : Prop := SplitShortFive

/-- Sub-goal 2 of the statement: one conjunct of the target. -/
def H2 : Prop := ∃ (A B : Type) (_ : Group A) (_ : Group B) (f : A →* B), ¬ Function.Bijective (comparison f)

/-- The target follows from the sub-goals above. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_255325.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_255325_R1
