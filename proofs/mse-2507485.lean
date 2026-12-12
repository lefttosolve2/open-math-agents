import OMAStatements.S_mse_2507485
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2507485.main := by
  intro K V _ _ _ ι v i h hli
  exact hli.ne_zero i h
