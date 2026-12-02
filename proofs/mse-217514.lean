import OMAStatements.S_mse_217514
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_217514.main := by
  intro A B hA hB bA bB
  exact ⟨bA.union bB, csSup_union bA hA bB hB⟩
