import OMAStatements.S_mse_607751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_607751.main := by
  intro n _ _ R _ S T hT hST
  rw [Matrix.isUnit_iff_isUnit_det] at hST ⊢
  rw [Matrix.det_mul] at hST
  exact isUnit_of_mul_isUnit_left hST
