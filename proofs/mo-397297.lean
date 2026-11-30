import OMAStatements.S_mo_397297
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397297.main := by
  intro x y
  rw [Matrix.charpoly_fin_two]
  simp [Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
