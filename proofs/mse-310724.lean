import OMAStatements.S_mse_310724
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_310724.main := by
  intro n _ _ R _ X Y Z hX hZ h
  rw [Matrix.isUnit_iff_isUnit_det] at hX hZ ⊢
  have hd : X.det = (X + Y).det * Z.det := by rw [← Matrix.det_mul, ← h]
  rw [hd] at hX
  exact isUnit_of_mul_isUnit_left hX
