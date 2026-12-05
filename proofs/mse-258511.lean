import OMAStatements.S_mse_258511
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_258511.main := by
  intro f hf
  exact continuousOn_univ.mp (hf.continuousOn isOpen_univ)
