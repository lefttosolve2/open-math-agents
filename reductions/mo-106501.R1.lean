import OMAStatements.S_mo_106501
import Mathlib

namespace OMA.R_mo_106501_R1

open OMA.S_mo_106501

/-- Sub-goal 1 of the statement: one conjunct of the target. -/
def H1 : Prop := ¬ ∃ s : Fibre →ₗ[ℚ] Total, Function.RightInverse s restrict

/-- Sub-goal 2 of the statement: one conjunct of the target. -/
def H2 : Prop := ∀ a b, s (fibreCup a b) = cup (s a) (s b)

/-- The target follows from the sub-goals above. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_106501.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_106501_R1
