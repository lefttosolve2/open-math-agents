import OMAStatements.S_mse_3778450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3778450.main := by
  intro m n A h
  have h1 := Matrix.rank_of_isUnit _ h
  rw [Fintype.card_fin] at h1
  calc m = (A * A.transpose).rank := h1.symm
    _ ≤ A.rank := Matrix.rank_mul_le_left _ _
    _ ≤ n := Matrix.rank_le_width A
