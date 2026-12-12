import OMAStatements.S_mse_2674562
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2674562.main := by
  intro a b c ha hc
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hc]
  congr 1
  simp only [Real.logb]
  ring
