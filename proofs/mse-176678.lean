import OMAStatements.S_mse_176678
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_176678.main := by
  intro n
  exact ⟨n.bitIndices.toFinset, by simp⟩
