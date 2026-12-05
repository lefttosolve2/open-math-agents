import OMAStatements.S_mse_1984920
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1984920.main := by
  intro n z h hz
  rw [geom_sum_eq hz, h]
  simp
