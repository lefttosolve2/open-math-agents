import OMAStatements.S_mo_430644
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_430644.main := by
  intro R _ a b c d
  simp only [Matrix.det_fin_three, Matrix.of_apply]
  ring
