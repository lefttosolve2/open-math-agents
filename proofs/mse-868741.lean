import OMAStatements.S_mse_868741
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_868741.main := by
  intro x
  exact ⟨add_zero x, zero_add x⟩
