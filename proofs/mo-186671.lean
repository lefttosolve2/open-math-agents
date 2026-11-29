import OMAStatements.S_mo_186671
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_186671.main := by
  have h := algebraicClosure.isAlgClosure (F := ℚ) (E := ℂ)
  exact h.isAlgClosed
