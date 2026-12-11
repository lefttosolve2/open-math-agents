import OMAStatements.S_mse_1196627
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1196627.main := by
  intro h
  have := h 2 le_rfl
  rw [show Finset.Icc 1 2 = {1, 2} by decide] at this
  norm_num [Finset.prod_pair] at this
