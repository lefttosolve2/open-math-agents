import OMAStatements.S_mo_302098
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302098.main := by
  first
    | decide
    | (refine ⟨by decide, by decide, ?_, by decide⟩; rfl)
