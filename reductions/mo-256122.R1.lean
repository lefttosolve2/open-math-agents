import OMAStatements.S_mo_256122
import Mathlib

namespace OMA.R_mo_256122_R1

open OMA.S_mo_256122

/-- Sub-goal 1 of the statement: one conjunct of the target. -/
def H1 : Prop := (¬ ∃ a : Fin 4 → ℕ, IsEulerBrick 4 a)

/-- Sub-goal 2 of the statement: one conjunct of the target. -/
def H2 : Prop := (¬ ∃ a : Fin 10 → ℕ, IsEulerBrick 10 a)

/-- The target follows from the sub-goals above. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_256122.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_256122_R1
