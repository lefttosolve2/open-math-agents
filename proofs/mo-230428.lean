import OMAStatements.S_mo_230428
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230428.main := by
  first
    | decide
    | (refine ⟨?_, rfl, rfl, rfl⟩; decide)
    | simp; decide
