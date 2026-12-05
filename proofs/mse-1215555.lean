import OMAStatements.S_mse_1215555
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1215555.main := by
  intro n K _ A k
  simp [Matrix.det_smul]
