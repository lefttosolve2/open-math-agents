import OMAStatements.S_mse_1335989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1335989.main := by
  intro a b c ha hb hc hc1
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb]
  congr 1
  simp only [Real.logb]
  ring
