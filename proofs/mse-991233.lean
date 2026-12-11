import OMAStatements.S_mse_991233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_991233.main := by
  intro n A h
  constructor
  · rw [← h]
    noncomm_ring
  · rw [← h]
    noncomm_ring
