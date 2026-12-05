import OMAStatements.S_mse_197990
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_197990.main := by
  intro a b
  first
  | (rw [Matrix.det_fin_three]; simp; ring)
  | (simp [Matrix.det_fin_three]; ring)
  | (rw [Matrix.det_fin_three]; simp)
