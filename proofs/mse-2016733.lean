import OMAStatements.S_mse_2016733
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2016733.main := by
  intro a b c
  first
  | (rw [Matrix.det_fin_three]; simp; ring)
  | (simp [Matrix.det_fin_three]; ring)
  | (rw [Matrix.det_fin_three]; simp)
