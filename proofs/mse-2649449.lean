import OMAStatements.S_mse_2649449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2649449.main := by
  intro a b c d e f
  simp [Matrix.det_fin_three] <;> ring
