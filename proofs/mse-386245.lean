import OMAStatements.S_mse_386245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_386245.main := by
  intro F _ m n A B h
  have h1 := Matrix.rank_mul_le_left A B
  rw [h, Matrix.rank_one] at h1
  have h2 := Matrix.rank_le_width A
  simp at h1 h2
  omega
