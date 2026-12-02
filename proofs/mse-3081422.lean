import OMAStatements.S_mse_3081422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3081422.main := by
  rintro ⟨e, he⟩
  have := (he 0).1
  simp at this
