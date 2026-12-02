import OMAStatements.S_mse_3262907
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3262907.main := by
  intro h
  have := Set.ext_iff.1 (h {0} ∅ ∅) 0
  simp at this
