import OMAStatements.S_mse_2862113
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2862113.main := by
  intro n A B hA hB
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq, hB.eq]
  exact eq_comm
