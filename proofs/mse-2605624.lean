import OMAStatements.S_mse_2605624
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2605624.main := by
  intro a b c ha hb hb1 hc
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hc, Real.logb, Real.logb]
  congr 1
  ring
