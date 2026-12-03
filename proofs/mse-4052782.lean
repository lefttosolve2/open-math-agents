import OMAStatements.S_mse_4052782
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4052782.main := by
  refine ⟨fun x => x, ?_, ?_⟩ <;> intro x <;> exact x.elim
